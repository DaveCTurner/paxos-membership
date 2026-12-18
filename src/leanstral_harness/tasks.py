"""Validated proof-engineering task documents."""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
from typing import Any, Mapping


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

    def to_dict(self) -> dict[str, Any]:
        return {
            "task_id": self.task_id,
            "intended_theorem": self.intended_theorem,
            "initial_prompt": self.initial_prompt,
            "retry_budget": self.retry_budget,
            "response_budget": self.response_budget,
            "project_root": str(self.project_root),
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
    return Task(
        task_id=_text(value["task_id"], "task_id"),
        intended_theorem=_text(value["intended_theorem"], "intended_theorem"),
        initial_prompt=_text(value["initial_prompt"], "initial_prompt"),
        retry_budget=_budget(value["retry_budget"], "retry_budget"),
        response_budget=_budget(value["response_budget"], "response_budget"),
        project_root=root,
    )


def load_task(path: str | Path) -> Task:
    """Read and validate a UTF-8 JSON task document."""
    path = Path(path)
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise TaskValidationError(f"invalid task JSON: {exc}") from exc
    return validate_task(value, base_dir=path.resolve().parent)
