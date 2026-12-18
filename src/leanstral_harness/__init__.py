"""Offline-safe proof-assistant harness primitives.

The package deliberately contains no model, HTTP, or RunPod client.  It loads
validated tasks, extracts candidates without joining fragments, invokes the
local Lean compiler through an injectable runner, and persists complete attempt
records.
"""

from .compiler import CompilationResult, Diagnostic, compile_candidate, parse_diagnostics
from .extraction import ExtractionResult, LeanBlock, extract_response
from .persistence import Attempt, save_attempt
from .structural import StructuralResult, check_structure
from .tasks import Task, TaskValidationError, load_task

__all__ = [
    "Attempt",
    "CompilationResult",
    "Diagnostic",
    "ExtractionResult",
    "LeanBlock",
    "StructuralResult",
    "Task",
    "TaskValidationError",
    "check_structure",
    "compile_candidate",
    "extract_response",
    "load_task",
    "parse_diagnostics",
    "save_attempt",
]
