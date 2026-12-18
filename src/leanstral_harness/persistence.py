"""Complete JSON and readable Markdown persistence for proof attempts."""

from __future__ import annotations

from dataclasses import dataclass, field
import json
from pathlib import Path
import re
from typing import Any, Mapping

from .compiler import CompilationResult
from .diagnostics import Diagnostic
from .structural import StructuralFinding, StructuralResult


_SAFE_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*\Z")


def _json_value(value: Any) -> Any:
    if hasattr(value, "to_dict"):
        return value.to_dict()
    raise TypeError(f"cannot serialize {type(value).__name__}")


def _render_markdown(value: Any, indent: int = 0) -> str:
    prefix = " " * indent
    if isinstance(value, Mapping):
        lines: list[str] = []
        for key, item in value.items():
            if isinstance(item, (Mapping, list)):
                lines.append(f"{prefix}- **{key}**:")
                lines.append(_render_markdown(item, indent + 2))
            else:
                lines.append(f"{prefix}- **{key}**: {item!r}")
        return "\n".join(lines)
    if isinstance(value, list):
        if not value:
            return prefix + "- []"
        lines = []
        for item in value:
            if isinstance(item, (Mapping, list)):
                lines.append(prefix + "-")
                lines.append(_render_markdown(item, indent + 2))
            else:
                lines.append(f"{prefix}- {item!r}")
        return "\n".join(lines)
    return f"{prefix}{value!r}"


def _fence(text: str) -> str:
    longest = max((len(match.group(0)) for match in re.finditer(r"`+", text)), default=0)
    marker = "`" * max(3, longest + 1)
    return f"{marker}text\n{text}\n{marker}"


@dataclass(frozen=True)
class Attempt:
    attempt_id: str
    parent_id: str | None
    task_id: str
    intended_theorem: str
    prompt_messages: list[dict[str, Any]]
    raw_response: str
    extracted_lean_blocks: list[dict[str, Any]]
    extraction_issues: list[dict[str, Any]]
    model: str | None
    usage: dict[str, Any]
    candidate_file_path: str | None
    compiler: CompilationResult | None
    router: dict[str, Any]
    retry_number: int
    repeated_diagnostic_count: int
    semantic_review: dict[str, Any]
    final_disposition: str
    structural_checks: StructuralResult | None = None
    finish_reason: str | None = None
    model_latency_seconds: float | None = None
    candidate_index: int | None = None
    statement_fidelity: dict[str, Any] | None = None
    request_max_tokens: int | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.attempt_id, str) or not _SAFE_ID.fullmatch(self.attempt_id):
            raise ValueError("attempt_id must be a safe, non-empty filename component")
        if self.parent_id is not None and (not isinstance(self.parent_id, str) or not self.parent_id.strip()):
            raise ValueError("parent_id must be null or a non-empty string")
        if not isinstance(self.task_id, str) or not self.task_id.strip():
            raise ValueError("task_id must be a non-empty string")
        if not isinstance(self.intended_theorem, str) or not self.intended_theorem.strip():
            raise ValueError("intended_theorem must be a non-empty string")
        if not isinstance(self.prompt_messages, list):
            raise ValueError("prompt_messages must be a list")
        if not isinstance(self.raw_response, str):
            raise ValueError("raw_response must be a string")
        for name in ("retry_number", "repeated_diagnostic_count"):
            value = getattr(self, name)
            if isinstance(value, bool) or not isinstance(value, int) or value < 0:
                raise ValueError(f"{name} must be a non-negative integer")
        if not isinstance(self.router, dict):
            raise ValueError("router must be an object")
        for key in ("classification", "action"):
            if not isinstance(self.router.get(key), str) or not self.router[key]:
                raise ValueError(f"router.{key} must be a non-empty string")
        if not isinstance(self.semantic_review, dict):
            raise ValueError("semantic_review must be an object")
        if not isinstance(self.final_disposition, str) or not self.final_disposition:
            raise ValueError("final_disposition must be a non-empty string")

    def to_dict(self) -> dict[str, Any]:
        return {
            "attempt_id": self.attempt_id,
            "parent_id": self.parent_id,
            "task_id": self.task_id,
            "intended_theorem": self.intended_theorem,
            "prompt_messages": self.prompt_messages,
            "raw_response": self.raw_response,
            "extracted_lean_blocks": self.extracted_lean_blocks,
            "extraction_issues": self.extraction_issues,
            "model": self.model,
            "usage": self.usage,
            "candidate_file_path": self.candidate_file_path,
            "compiler": self.compiler.to_dict() if self.compiler else None,
            "router": self.router,
            "router_classification": self.router["classification"],
            "router_action": self.router["action"],
            "retry_number": self.retry_number,
            "repeated_diagnostic_count": self.repeated_diagnostic_count,
            "semantic_review": self.semantic_review,
            "final_disposition": self.final_disposition,
            "structural_checks": self.structural_checks.to_dict() if self.structural_checks else None,
            "finish_reason": self.finish_reason,
            "model_latency_seconds": self.model_latency_seconds,
            "candidate_index": self.candidate_index,
            "statement_fidelity": self.statement_fidelity,
            "request_max_tokens": self.request_max_tokens,
        }

    @classmethod
    def from_dict(cls, value: Mapping[str, Any]) -> Attempt:
        if not isinstance(value, Mapping):
            raise ValueError("attempt must be an object")
        if value.get("compiler"):
            compiler_data = dict(value["compiler"])
            compiler_data["diagnostics"] = [Diagnostic(**item) for item in compiler_data.get("diagnostics", [])]
            compiler = CompilationResult(**compiler_data)
        else:
            compiler = None
        structural = None
        if value.get("structural_checks"):
            structural_data = dict(value["structural_checks"])
            structural_data["findings"] = [StructuralFinding(**item) for item in structural_data.get("findings", [])]
            structural = StructuralResult(**structural_data)
        return cls(
            attempt_id=value["attempt_id"],
            parent_id=value.get("parent_id"),
            task_id=value["task_id"],
            intended_theorem=value["intended_theorem"],
            prompt_messages=value["prompt_messages"],
            raw_response=value["raw_response"],
            extracted_lean_blocks=value["extracted_lean_blocks"],
            extraction_issues=value.get("extraction_issues", []),
            model=value.get("model"),
            usage=value.get("usage", {}),
            candidate_file_path=value.get("candidate_file_path"),
            compiler=compiler,
            router=value.get("router", {
                "classification": value.get("router_classification"),
                "action": value.get("router_action"),
            }),
            retry_number=value["retry_number"],
            repeated_diagnostic_count=value["repeated_diagnostic_count"],
            semantic_review=value.get("semantic_review", {"status": "not_performed"}),
            final_disposition=value["final_disposition"],
            structural_checks=structural,
            finish_reason=value.get("finish_reason"),
            model_latency_seconds=value.get("model_latency_seconds"),
            candidate_index=value.get("candidate_index"),
            statement_fidelity=value.get("statement_fidelity"),
            request_max_tokens=value.get("request_max_tokens"),
        )

    def to_markdown(self) -> str:
        blocks = "\n\n".join(
            f"### Lean block {block['index']} ({block['language']})\n\n{_fence(block['text'])}"
            for block in self.extracted_lean_blocks
        ) or "_No Lean blocks extracted._"
        compiler = self.compiler
        compiler_section = "Compilation was not run."
        if compiler is not None:
            compiler_section = (
                f"- **Command:** `{' '.join(compiler.command)}`\n"
                f"- **Exit code:** {compiler.exit_code}\n"
                f"- **Duration (seconds):** {compiler.duration_seconds}\n\n"
                f"### Compiler stdout\n\n{_fence(compiler.stdout)}\n\n"
                f"### Compiler stderr\n\n{_fence(compiler.stderr)}\n\n"
                f"### Compiler diagnostics\n\n{_render_markdown([item.to_dict() for item in compiler.diagnostics])}"
            )
        return (
            f"# Attempt {self.attempt_id}\n\n"
            f"## Identity\n\n{_render_markdown({key: self.to_dict()[key] for key in (
                'attempt_id', 'parent_id', 'task_id', 'intended_theorem', 'model',
                'retry_number', 'repeated_diagnostic_count', 'final_disposition')})}\n\n"
            f"## Prompt messages actually sent\n\n{_fence(json.dumps(self.prompt_messages, indent=2, ensure_ascii=False))}\n\n"
            f"## Raw model response\n\n{_fence(self.raw_response)}\n\n"
            f"## Extracted Lean blocks\n\n{blocks}\n\n"
            f"## Extraction issues\n\n{_render_markdown(self.extraction_issues)}\n\n"
            f"## Model usage\n\n{_render_markdown(self.usage)}\n\n"
            f"## Candidate\n\n{self.candidate_file_path or 'No candidate selected.'}\n\n"
            f"## Model call\n\n{_render_markdown({'finish_reason': self.finish_reason, 'latency_seconds': self.model_latency_seconds})}\n\n"
            f"## Structural checks\n\n{_render_markdown(self.structural_checks.to_dict() if self.structural_checks else None)}\n\n"
            f"## Compiler result\n\n{compiler_section}\n\n"
            f"## Router decision\n\n{_render_markdown(self.router)}\n\n"
            f"## Semantic review\n\n{_render_markdown(self.semantic_review)}\n"
        )


def save_attempt(attempt: Attempt, output_dir: str | Path) -> tuple[Path, Path]:
    """Write one attempt as matching ``.json`` and ``.md`` files."""
    directory = Path(output_dir)
    directory.mkdir(parents=True, exist_ok=True)
    json_path = directory / f"{attempt.attempt_id}.json"
    markdown_path = directory / f"{attempt.attempt_id}.md"
    json_path.write_text(json.dumps(attempt.to_dict(), indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    markdown_path.write_text(attempt.to_markdown(), encoding="utf-8")
    return json_path, markdown_path
