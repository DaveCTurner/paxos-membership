"""Validated proof-engineering task documents."""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
from typing import Any, Mapping


DEFAULT_CONTEXT_WINDOW = 65536
DEFAULT_CONTEXT_BUDGET = 0.8
DEFAULT_TEMPERATURE = 1.0
DEFAULT_REASONING_EFFORT = "high"
_REASONING_EFFORTS = {"none", "low", "medium", "high"}


class TaskValidationError(ValueError):
    """A task document does not satisfy the harness schema."""


@dataclass(frozen=True)
class Task:
    task_id: str
    intended_theorem: str
    initial_prompt: str
    retry_budget: int
    response_budget: int
    project_root: Path
    output_dir: Path | None = None
    model: str | None = None
    max_tokens: int = 2048
    fixed_source: str | None = None
    context_window: int = DEFAULT_CONTEXT_WINDOW
    context_budget: float = DEFAULT_CONTEXT_BUDGET
    temperature: float = DEFAULT_TEMPERATURE
    reasoning_effort: str = DEFAULT_REASONING_EFFORT

    def to_dict(self) -> dict[str, Any]:
        return {
            "task_id": self.task_id,
            "intended_theorem": self.intended_theorem,
            "initial_prompt": self.initial_prompt,
            "retry_budget": self.retry_budget,
            "response_budget": self.response_budget,
            "project_root": str(self.project_root),
            "output_dir": str(self.output_dir) if self.output_dir else None,
            "model": self.model,
            "max_tokens": self.max_tokens,
            "fixed_source": self.fixed_source,
            "context_window": self.context_window,
            "context_budget": self.context_budget,
            "temperature": self.temperature,
            "reasoning_effort": self.reasoning_effort,
        }


def _text(value: Any, field: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise TaskValidationError(f"{field} must be a non-empty string")
    return value


def _budget(value: Any, field: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise TaskValidationError(f"{field} must be a non-negative integer")
    return value


def validate_task(value: Mapping[str, Any], *, base_dir: Path | None = None) -> Task:
    """Validate a decoded task, resolving a relative project root beside it."""
    if not isinstance(value, Mapping):
        raise TaskValidationError("task must be a JSON object")
    required = {
        "task_id",
        "intended_theorem",
        "initial_prompt",
        "retry_budget",
        "response_budget",
        "project_root",
    }
    missing = sorted(required.difference(value))
    if missing:
        raise TaskValidationError(f"missing required fields: {', '.join(missing)}")
    root_value = _text(value["project_root"], "project_root")
    root = Path(root_value).expanduser()
    if not root.is_absolute():
        root = (base_dir or Path.cwd()) / root
    root = root.resolve()
    if not root.is_dir():
        raise TaskValidationError(f"project_root is not a directory: {root}")
    output = value.get("output_dir")
    output_dir = None
    if output is not None:
        if not isinstance(output, str) or not output.strip():
            raise TaskValidationError("output_dir must be a non-empty string when present")
        output_dir = Path(output).expanduser()
        if not output_dir.is_absolute():
            output_dir = (base_dir or Path.cwd()) / output_dir
        output_dir = output_dir.resolve()
    model = value.get("model")
    if model is not None and (not isinstance(model, str) or not model.strip()):
        raise TaskValidationError("model must be a non-empty string when present")
    max_tokens = value.get("max_tokens", 2048)
    if isinstance(max_tokens, bool) or not isinstance(max_tokens, int) or max_tokens < 1:
        raise TaskValidationError("max_tokens must be a positive integer")
    fixed_source = value.get("fixed_source")
    if fixed_source is not None and (not isinstance(fixed_source, str) or not fixed_source.strip()):
        raise TaskValidationError("fixed_source must be a non-empty string when present")
    context_window = value.get("context_window", DEFAULT_CONTEXT_WINDOW)
    if isinstance(context_window, bool) or not isinstance(context_window, int) or context_window < 1:
        raise TaskValidationError("context_window must be a positive integer")
    context_budget = value.get("context_budget", DEFAULT_CONTEXT_BUDGET)
    if (
        isinstance(context_budget, bool)
        or not isinstance(context_budget, (int, float))
        or not 0 < context_budget <= 1
    ):
        raise TaskValidationError("context_budget must be a number in (0, 1]")
    temperature = value.get("temperature", DEFAULT_TEMPERATURE)
    if isinstance(temperature, bool) or not isinstance(temperature, (int, float)) or not 0 <= temperature <= 2:
        raise TaskValidationError("temperature must be a number in [0, 2]")
    reasoning_effort = value.get("reasoning_effort", DEFAULT_REASONING_EFFORT)
    if reasoning_effort not in _REASONING_EFFORTS:
        raise TaskValidationError("reasoning_effort must be one of: none, low, medium, high")
    return Task(
        task_id=_text(value["task_id"], "task_id"),
        intended_theorem=_text(value["intended_theorem"], "intended_theorem"),
        initial_prompt=_text(value["initial_prompt"], "initial_prompt"),
        retry_budget=_budget(value["retry_budget"], "retry_budget"),
        response_budget=_budget(value["response_budget"], "response_budget"),
        project_root=root,
        output_dir=output_dir,
        model=model,
        max_tokens=max_tokens,
        fixed_source=fixed_source,
        context_window=context_window,
        context_budget=float(context_budget),
        temperature=float(temperature),
        reasoning_effort=reasoning_effort,
    )


def load_task(path: str | Path) -> Task:
    """Read and validate a UTF-8 JSON task document."""
    path = Path(path)
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise TaskValidationError(f"invalid task JSON: {exc}") from exc
    return validate_task(value, base_dir=path.resolve().parent)
