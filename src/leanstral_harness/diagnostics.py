"""Structured Lean compiler diagnostics and stable failure fingerprints."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import re
from typing import Any


_LOCATION = re.compile(
    r"^(?P<file>.+?):(?P<line>\d+):(?:(?P<column>\d+):)?\s*"
    r"(?P<severity>error|warning|info)(?:\((?P<code>[^)\r\n]+)\))?:\s*(?P<message>.*)$"
)


@dataclass(frozen=True)
class Diagnostic:
    severity: str
    file: str
    line: int
    column: int
    message: str
    excerpt: str
    category: str = "other"
    code: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "severity": self.severity,
            "file": self.file,
            "line": self.line,
            "column": self.column,
            "message": self.message,
            "excerpt": self.excerpt,
            "category": self.category,
            "code": self.code,
        }


def classify_diagnostic(message: str, code: str | None = None) -> str:
    """Assign a deterministic category without dropping identifier evidence."""
    lowered = message.lower()
    normalized_code = (code or "").lower()
    if normalized_code == "lean.unknownidentifier" or normalized_code.endswith(".unknownidentifier"):
        return "unknown_identifier"
    if re.search(r"unknown (?:identifier|constant)|unresolved reference|unknown (?:module|namespace)|object file .* of module .* does not exist", lowered):
        return "unknown_identifier"
    if re.search(r"application type mismatch|type mismatch", lowered):
        return "application_type_mismatch"
    if re.search(r"parse error|unexpected token|syntax error|expected .*token", lowered):
        return "syntax_error"
    if re.search(r"made no progress|no progress", lowered):
        return "tactic_no_progress"
    if "unsolved goal" in lowered and re.search(r"omega|arith|linear|nat|\bint\b", lowered):
        return "unsolved_arithmetic"
    return "other"


def parse_diagnostics(output: str, *, source: str | None = None) -> list[Diagnostic]:
    """Parse location-prefixed diagnostics from combined compiler output."""
    if not isinstance(output, str):
        raise TypeError("output must be a string")
    lines = output.splitlines()
    source_lines = source.splitlines() if source is not None else None
    diagnostics: list[Diagnostic] = []
    for index, line in enumerate(lines):
        match = _LOCATION.match(line)
        if match is None:
            continue
        line_number = int(match.group("line"))
        column = int(match.group("column") or 0)
        excerpt = ""
        if source_lines is not None and 1 <= line_number <= len(source_lines):
            excerpt = source_lines[line_number - 1]
        elif index + 1 < len(lines) and lines[index + 1].strip() and not _LOCATION.match(lines[index + 1]):
            excerpt = lines[index + 1]
        message = match.group("message").strip()
        diagnostics.append(
            Diagnostic(
                severity=match.group("severity"),
                file=match.group("file"),
                line=line_number,
                column=column,
                message=message,
                excerpt=excerpt,
                category=classify_diagnostic(message, match.group("code")),
                code=match.group("code"),
            )
        )
    return diagnostics


def fingerprint_diagnostic(diagnostic: Diagnostic) -> str:
    """Hash category and identifiers, ignoring paths, positions, and spacing."""
    filename = re.split(r"[/\\]", diagnostic.file)[-1]
    message = re.sub(r"\s+", " ", diagnostic.message).strip()
    message = re.sub(r"(['\"])(?:[^'\"]*[/\\])([^/\\'\"]+)\1", r"\1\2\1", message)
    payload = f"{diagnostic.severity}|{diagnostic.category}|{filename}|{message}"
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()
