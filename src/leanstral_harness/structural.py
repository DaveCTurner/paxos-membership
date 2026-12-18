"""Conservative structural checks on candidate Lean source and axiom audits."""

from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any


_FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide|axiom)\b")
_SORRY_AX = re.compile(r"\bsorryAx\b")


@dataclass(frozen=True)
class StructuralFinding:
    token: str
    line: int
    column: int
    excerpt: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "token": self.token,
            "line": self.line,
            "column": self.column,
            "excerpt": self.excerpt,
        }


@dataclass(frozen=True)
class StructuralResult:
    accepted: bool
    findings: list[StructuralFinding] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {"accepted": self.accepted, "findings": [finding.to_dict() for finding in self.findings]}


def mask_non_code(source: str) -> str:
    """Mask comments and string literals while retaining offsets and newlines."""
    output = list(source)
    index = 0
    while index < len(source):
        if source.startswith("--", index):
            end = source.find("\n", index)
            end = len(source) if end < 0 else end
            output[index:end] = " " * (end - index)
            index = end
        elif source.startswith("/-", index):
            depth = 1
            index += 2
            output[index - 2 : index] = "  "
            while index < len(source) and depth:
                if source.startswith("/-", index):
                    depth += 1
                    output[index : index + 2] = "  "
                    index += 2
                elif source.startswith("-/", index):
                    depth -= 1
                    output[index : index + 2] = "  "
                    index += 2
                else:
                    if source[index] != "\n":
                        output[index] = " "
                    index += 1
        elif source[index] == '"':
            output[index] = " "
            index += 1
            while index < len(source):
                if source[index] == "\\":
                    output[index] = " "
                    index += 1
                    if index < len(source):
                        if source[index] != "\n":
                            output[index] = " "
                        index += 1
                elif source[index] == '"':
                    output[index] = " "
                    index += 1
                    break
                else:
                    if source[index] != "\n":
                        output[index] = " "
                    index += 1
        else:
            index += 1
    return "".join(output)


def _line_details(source: str, offset: int) -> tuple[int, int, str]:
    line = source.count("\n", 0, offset) + 1
    start = source.rfind("\n", 0, offset) + 1
    end = source.find("\n", offset)
    end = len(source) if end < 0 else end
    return line, offset - start + 1, source[start:end]


def check_structure(source: str) -> StructuralResult:
    """Reject placeholders and axiom declarations outside comments/strings.

    Every explicit ``axiom`` declaration in a candidate is rejected: a
    candidate is a complete replacement, not an unchecked patch against an
    unknown declaration baseline.  Mentions in comments or strings are inert.
    """
    if not isinstance(source, str):
        raise TypeError("source must be a string")
    masked = mask_non_code(source)
    findings = [
        StructuralFinding(match.group(0), *_line_details(source, match.start()))
        for match in _FORBIDDEN.finditer(masked)
    ]
    return StructuralResult(accepted=not findings, findings=findings)


def check_axiom_audit(audit: str) -> bool:
    """Return whether compiler audit output contains ``sorryAx`` evidence."""
    if not isinstance(audit, str):
        raise TypeError("audit must be a string")
    return _SORRY_AX.search(audit) is not None
