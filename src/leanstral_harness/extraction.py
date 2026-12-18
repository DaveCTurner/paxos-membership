"""Lossless, ordered extraction of Lean fenced blocks from model responses."""

from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any


_OPEN = re.compile(r"^[ \t]{0,3}(?P<fence>`{3,}|~{3,})(?P<info>[^\r\n]*)(?:\r?\n|$)")
_CLOSE = re.compile(r"^[ \t]{0,3}(?P<fence>`{3,}|~{3,})[ \t]*(?:\r?\n|$)")
_LEAN_LANGUAGES = {"", "lean", "lean4"}


@dataclass(frozen=True)
class LeanBlock:
    index: int
    language: str
    text: str
    start: int
    end: int

    @property
    def code(self) -> str:
        return self.text

    def to_dict(self) -> dict[str, Any]:
        return {
            "index": self.index,
            "language": self.language,
            "text": self.text,
            "start": self.start,
            "end": self.end,
        }


@dataclass(frozen=True)
class ExtractionIssue:
    kind: str
    message: str
    offset: int

    def to_dict(self) -> dict[str, Any]:
        return {"kind": self.kind, "message": self.message, "offset": self.offset}


@dataclass(frozen=True)
class ExtractionResult:
    blocks: list[LeanBlock] = field(default_factory=list)
    issues: list[ExtractionIssue] = field(default_factory=list)
    whole_response_candidate: bool = False

    @property
    def has_issues(self) -> bool:
        return bool(self.issues)

    def to_dict(self) -> dict[str, Any]:
        return {
            "blocks": [block.to_dict() for block in self.blocks],
            "issues": [issue.to_dict() for issue in self.issues],
            "whole_response_candidate": self.whole_response_candidate,
        }


def extract_response(response: str, *, whole_response: bool = False) -> ExtractionResult:
    """Extract complete Lean blocks in source order without combining them.

    Fence delimiter lines and their terminating newlines are not source text;
    every other character inside a block is preserved.  An unterminated fence
    produces a truncated issue and no invented source.  A whole-response
    candidate is created only on explicit request and only when there is no
    fence at all.  Multiple complete Lean blocks remain separate candidates.
    """
    if not isinstance(response, str):
        raise TypeError("response must be a string")
    blocks: list[LeanBlock] = []
    issues: list[ExtractionIssue] = []
    cursor = 0
    saw_fence = False
    while cursor < len(response):
        line_end = response.find("\n", cursor)
        line_end = len(response) if line_end < 0 else line_end + 1
        line = response[cursor:line_end]
        opening = _OPEN.match(line)
        if opening is None:
            # A delimiter with no final newline is still a fence, not prose.
            if re.match(r"^[ \t]{0,3}(?:`{3,}|~{3,})", line):
                saw_fence = True
            cursor = line_end
            continue
        saw_fence = True
        fence = opening.group("fence")
        info = opening.group("info").strip()
        language = info.split(maxsplit=1)[0].lower() if info else ""
        body_start = cursor + opening.end()
        closing_start = None
        mismatched_closing = False
        scan = body_start
        while scan < len(response):
            end = response.find("\n", scan)
            end = len(response) if end < 0 else end + 1
            closing = _CLOSE.match(response[scan:end])
            if closing is not None:
                if closing.group("fence")[0] == fence[0] and len(closing.group("fence")) >= len(fence):
                    closing_start = scan
                    break
                mismatched_closing = True
            scan = end
        if closing_start is None:
            kind = "malformed" if mismatched_closing else "truncated"
            issues.append(ExtractionIssue(kind, f"unterminated {language or 'unlabelled'} fenced block", cursor))
            cursor = len(response)
            break
        cursor = closing_start
        end = response.find("\n", closing_start)
        cursor = len(response) if end < 0 else end + 1
        if language in _LEAN_LANGUAGES:
            body_end = closing_start
            if body_end > body_start and response[body_end - 1] == "\n":
                body_end -= 1
                if body_end > body_start and response[body_end - 1] == "\r":
                    body_end -= 1
            blocks.append(
                LeanBlock(
                    index=len(blocks),
                    language=language,
                    text=response[body_start:body_end],
                    start=body_start,
                    end=body_end,
                )
            )
    whole = whole_response and bool(response.strip()) and not saw_fence
    if whole:
        blocks.append(LeanBlock(index=0, language="lean", text=response, start=0, end=len(response)))
    if not blocks and not issues:
        issues.append(ExtractionIssue("no_block", "response contains no Lean fenced block", 0))
    return ExtractionResult(blocks=blocks, issues=issues, whole_response_candidate=whole)
