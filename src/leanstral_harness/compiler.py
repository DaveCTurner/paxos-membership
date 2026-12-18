"""Local candidate compilation with captured command evidence."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import subprocess
import tempfile
import time
from typing import Any, Callable

from .diagnostics import Diagnostic, parse_diagnostics


Runner = Callable[..., subprocess.CompletedProcess[str]]


@dataclass(frozen=True)
class CompilationResult:
    candidate_path: str
    command: list[str]
    exit_code: int
    stdout: str
    stderr: str
    duration_seconds: float
    diagnostics: list[Diagnostic] = field(default_factory=list)

    @property
    def success(self) -> bool:
        return self.exit_code == 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "candidate_path": self.candidate_path,
            "command": self.command,
            "exit_code": self.exit_code,
            "stdout": self.stdout,
            "stderr": self.stderr,
            "duration_seconds": self.duration_seconds,
            "diagnostics": [diagnostic.to_dict() for diagnostic in self.diagnostics],
        }


def _default_runner(command: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, check=False, **kwargs)


def compile_candidate(
    source: str,
    project_root: str | Path,
    *,
    filename: str = "Candidate.lean",
    timeout: float = 300,
    runner: Runner | None = None,
    clock: Callable[[], float] = time.monotonic,
) -> CompilationResult:
    """Compile exactly one candidate in a temporary file inside the project.

    The runner is injectable so replay/tests can supply captured subprocess
    results without invoking Lean.  Temporary sources are removed after the
    call; their historical path and complete command remain in the result.
    """
    if not isinstance(source, str):
        raise TypeError("source must be a string")
    if Path(filename).name != filename or not filename.endswith(".lean"):
        raise ValueError("filename must be a plain .lean filename")
    root = Path(project_root).resolve()
    if not root.is_dir():
        raise ValueError(f"project_root is not a directory: {root}")
    scratch = root / ".tmp"
    scratch.mkdir(parents=True, exist_ok=True)
    invoke = runner or _default_runner
    with tempfile.TemporaryDirectory(prefix="leanstral-candidate-", dir=scratch) as temporary:
        candidate = Path(temporary) / filename
        candidate.write_text(source, encoding="utf-8")
        command = ["lake", "env", "lean", str(candidate)]
        started = clock()
        try:
            completed = invoke(
                command,
                cwd=root,
                capture_output=True,
                text=True,
                timeout=timeout,
                check=False,
            )
            exit_code = completed.returncode
            stdout = completed.stdout or ""
            stderr = completed.stderr or ""
        except subprocess.TimeoutExpired as exc:
            exit_code = 124
            stdout = _text(exc.stdout)
            stderr = _text(exc.stderr)
            if not stderr:
                stderr = f"compiler timed out after {timeout} seconds"
        except OSError as exc:
            exit_code = 127
            stdout = ""
            stderr = str(exc)
        duration = round(clock() - started, 6)
        diagnostics = parse_diagnostics(stdout + "\n" + stderr, source=source)
        return CompilationResult(
            candidate_path=str(candidate),
            command=command,
            exit_code=exit_code,
            stdout=stdout,
            stderr=stderr,
            duration_seconds=duration,
            diagnostics=diagnostics,
        )


def _text(value: str | bytes | None) -> str:
    if isinstance(value, bytes):
        return value.decode("utf-8", errors="replace")
    return value or ""
