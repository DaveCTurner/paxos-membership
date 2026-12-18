"""Secret-safe OpenAI-compatible transport and model readiness checks."""

from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, field
import json
from pathlib import Path
import time
from typing import Any, Callable, Protocol
from urllib.error import HTTPError, URLError
from urllib.parse import urlparse
from urllib.request import Request, urlopen


DEFAULT_MODEL = "mistralai/Leanstral-1.5-119B-A6B"
USER_AGENT = "leanstral-harness/1"


class TransportError(RuntimeError):
    """A sanitized transport failure; endpoint and credentials are never included."""

    def __init__(self, message: str, *, status: int | None = None) -> None:
        super().__init__(message)
        self.status = status


class InfrastructureError(RuntimeError):
    """The model endpoint is unavailable; no pod lifecycle action is implied."""


@dataclass(frozen=True)
class EndpointConfig:
    base_url: str = field(repr=False)
    api_key: str = field(repr=False)

    def __post_init__(self) -> None:
        parsed = urlparse(self.base_url)
        if parsed.scheme not in {"http", "https"} or not parsed.netloc:
            raise ValueError("endpoint configuration has an invalid API base URL")
        if not self.api_key.strip():
            raise ValueError("endpoint configuration has an empty API key")


def load_endpoint_config(state_dir: str | Path) -> EndpointConfig:
    """Load only the proxy URL and key from tracked local state."""
    directory = Path(state_dir)
    try:
        state = json.loads((directory / "leanstral-pod-state.json").read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        raise InfrastructureError("tracked endpoint state is unavailable") from None
    if not isinstance(state, dict):
        raise InfrastructureError("tracked endpoint state is invalid")
    base_url = state.get("proxyUrl", state.get("proxy_url"))
    if not isinstance(base_url, str) or not base_url.strip():
        raise InfrastructureError("tracked endpoint state has no proxy URL")
    try:
        api_key = (directory / "leanstral-vllm-key").read_text(encoding="utf-8").strip()
    except (OSError, UnicodeError):
        raise InfrastructureError("tracked endpoint key is unavailable") from None
    try:
        return EndpointConfig(base_url.strip().rstrip("/"), api_key)
    except ValueError:
        raise InfrastructureError("tracked endpoint configuration is invalid") from None


@dataclass(frozen=True)
class ChatResult:
    messages: list[dict[str, Any]]
    content: str
    model: str | None
    usage: dict[str, Any]
    finish_reason: str | None
    latency_seconds: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "messages": self.messages,
            "content": self.content,
            "model": self.model,
            "usage": self.usage,
            "finish_reason": self.finish_reason,
            "latency_seconds": self.latency_seconds,
        }


class Transport(Protocol):
    def models(self) -> dict[str, Any]: ...

    def chat(self, messages: list[dict[str, Any]], *, model: str, max_tokens: int, **kwargs) -> ChatResult: ...


class HttpTransport:
    """Standard-library client whose diagnostics cannot disclose its secrets."""

    def __init__(
        self,
        config: EndpointConfig,
        *,
        timeout: float = 1800,
        opener: Callable[[Request, float], Any] | None = None,
        clock: Callable[[], float] = time.monotonic,
    ) -> None:
        self._config = config
        self._timeout = timeout
        self._opener = opener or urlopen
        self._clock = clock

    def _post(self, path: str, payload: dict[str, Any]) -> tuple[dict[str, Any], float]:
        started = self._clock()
        request = Request(
            self._config.base_url + path,
            data=json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": "application/json", "Authorization": f"Bearer {self._config.api_key}", "User-Agent": USER_AGENT},
            method="POST",
        )
        try:
            with self._opener(request, timeout=self._timeout) as response:
                body = response.read()
                status = getattr(response, "status", 200)
            if status != 200:
                raise TransportError(f"model endpoint returned HTTP {status}", status=status)
            value = json.loads(body.decode("utf-8"))
        except HTTPError as exc:
            raise TransportError(f"model endpoint returned HTTP {exc.code}", status=exc.code) from None
        except TimeoutError:
            raise TransportError("model endpoint request timed out") from None
        except URLError as exc:
            raise TransportError("model endpoint request timed out" if "timed out" in str(exc.reason) else "model endpoint request failed") from None
        except OSError:
            raise TransportError("model endpoint request failed") from None
        except (UnicodeError, json.JSONDecodeError):
            raise TransportError("model endpoint returned invalid JSON") from None
        if not isinstance(value, dict):
            raise TransportError("model endpoint returned an invalid response")
        return value, self._clock() - started

    def models(self) -> dict[str, Any]:
        request = Request(
            self._config.base_url + "/v1/models",
            headers={"Authorization": f"Bearer {self._config.api_key}", "User-Agent": USER_AGENT},
        )
        try:
            with self._opener(request, timeout=self._timeout) as response:
                body = response.read()
                status = getattr(response, "status", 200)
            if status != 200:
                raise TransportError(f"model endpoint returned HTTP {status}", status=status)
            value = json.loads(body.decode("utf-8"))
        except HTTPError as exc:
            raise TransportError(f"model endpoint returned HTTP {exc.code}", status=exc.code) from None
        except (URLError, TimeoutError, OSError):
            raise TransportError("model endpoint request failed") from None
        except (UnicodeError, json.JSONDecodeError):
            raise TransportError("model endpoint returned invalid JSON") from None
        if not isinstance(value, dict):
            raise TransportError("model endpoint returned an invalid response")
        return value

    def chat(
        self, messages: list[dict[str, Any]], *, model: str, max_tokens: int,
        temperature: float = 1.0, reasoning_effort: str = "high",
    ) -> ChatResult:
        sent = deepcopy(messages)
        payload: dict[str, Any] = {
            "model": model, "messages": sent, "max_tokens": max_tokens,
            "temperature": temperature, "reasoning_effort": reasoning_effort,
        }
        value, latency = self._post("/v1/chat/completions", payload)
        choices = value.get("choices")
        if not isinstance(choices, list) or not choices or not isinstance(choices[0], dict):
            raise TransportError("model endpoint returned no completion choice")
        choice = choices[0]
        message = choice.get("message")
        content = message.get("content") if isinstance(message, dict) else None
        reasoning = message.get("reasoning") if isinstance(message, dict) else None
        if not isinstance(content, str) and not (isinstance(reasoning, str) and reasoning.strip()):
            raise TransportError("model endpoint returned no text content")
        if not isinstance(content, str):
            content = ""
        usage = value.get("usage", {})
        finish_reason = choice.get("finish_reason")
        return ChatResult(
            messages=sent,
            content=content,
            model=value.get("model") if isinstance(value.get("model"), str) else model,
            usage=usage if isinstance(usage, dict) else {},
            finish_reason=finish_reason if isinstance(finish_reason, str) else None,
            latency_seconds=latency,
        )


@dataclass(frozen=True)
class ReadinessResult:
    ready: bool
    probes: int
    waits: int
    elapsed_seconds: float
    state: str


def wait_for_models(
    transport: Transport,
    *,
    max_probes: int = 30,
    interval: float = 5,
    sleep: Callable[[float], None] = time.sleep,
    clock: Callable[[], float] = time.monotonic,
) -> ReadinessResult:
    """Probe model availability without consulting or mutating pod state."""
    if max_probes < 1:
        raise ValueError("max_probes must be positive")
    started = clock()
    probes = 0
    while probes < max_probes:
        probes += 1
        try:
            value = transport.models()
            data = value.get("data") if isinstance(value, dict) else None
            if isinstance(data, list) and data:
                return ReadinessResult(True, probes, probes - 1, clock() - started, "ready")
        except TransportError:
            pass
        if probes < max_probes:
            sleep(interval)
    return ReadinessResult(False, probes, probes - 1, clock() - started, "waiting")
