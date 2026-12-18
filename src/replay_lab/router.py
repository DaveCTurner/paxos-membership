"""Classify proof attempts and compiler diagnostics deterministically.

This is the offline routing prior art.  It rejects forbidden placeholders,
recognizes common Lean diagnostic classes, records diagnostic fingerprints, and
chooses a next action such as a targeted retry, mechanical repair, semantic
review, or escalation.  It is deliberately local and deterministic so that
replay results can be reproduced without calling Leanstral or RunPod.
"""

from __future__ import annotations

import argparse
import json
import re
from collections import Counter
from pathlib import Path
from typing import Any

from . import diagnostic_blocks, extract_fenced_blocks, find_forbidden_tokens, read_json, strip_lean_comments_and_strings


_COMPILER_KEYS = (
    "compiler_result",
    "compile_result",
    "historical_compiler",
    "historical_compiler_result",
    "build_result",
    "compiler",
)


def _blocks(attempt: dict[str, Any]) -> list[dict[str, Any]]:
    value = attempt.get("lean_blocks")
    if isinstance(value, list):
        return [block if isinstance(block, dict) else {"index": index, "code": str(block)} for index, block in enumerate(value)]
    if isinstance(value, dict):
        return [value]
    source = attempt.get("lean_source") or attempt.get("source") or ""
    if isinstance(source, str) and source.strip():
        return [{"index": 0, "language": "lean", "code": source}]
    response = attempt.get("response", attempt.get("output", ""))
    if isinstance(response, str):
        return [block for block in extract_fenced_blocks(response) if block["language"] in ("lean", "lean4")]
    return []


def _text(value: Any) -> str:
    if value is None:
        return ""
    if isinstance(value, str):
        return value
    if isinstance(value, list):
        return "\n".join(_text(item) for item in value)
    if isinstance(value, dict):
        for key in ("output", "stdout", "stderr", "text", "message"):
            if key in value:
                return _text(value[key])
    return str(value)


def compiler_evidence(attempt: dict[str, Any]) -> tuple[bool, bool | None, str]:
    """Return ``(ran, succeeded, output)`` from historical compiler evidence."""
    result: Any = None
    present = False
    for key in _COMPILER_KEYS:
        if key in attempt:
            result = attempt[key]
            present = True
            break

    if not present:
        output = _text(attempt.get("compiler_output"))
        ran = bool(attempt.get("compiler_ran", bool(output)))
        success = ("error:" not in output.lower()) if ran and output.strip() else None
        return ran, success, output

    if isinstance(result, dict):
        ran_value = result.get("ran", result.get("compiler_ran"))
        ran = bool(ran_value) if ran_value is not None else True
        exit_code = result.get("exit_code")
        if isinstance(exit_code, int):
            ran = ran and ran_value is not False
        success: bool | None = None
        for key in ("success", "succeeded", "ok"):
            if isinstance(result.get(key), bool):
                success = result[key]
                break
        if success is None and isinstance(exit_code, int):
            success = exit_code == 0
        output_parts: list[str] = []
        for key in ("stdout", "stderr", "output", "text"):
            value = _text(result.get(key))
            if value and value not in output_parts:
                output_parts.append(value)
        errors = result.get("errors")
        if isinstance(errors, list):
            error_text = "\n".join(_text(error) for error in errors if _text(error))
            if error_text and error_text not in output_parts:
                output_parts.append(error_text)
        output = "\n".join(output_parts)
        if success is None and output.strip():
            success = "error:" not in output.lower()
        return ran, success, output

    if isinstance(result, bool):
        return result, result if result else None, ""
    output = _text(result)
    if not output.strip():
        return False, None, ""
    return True, "error:" not in output.lower(), output


def _normalized_statement(value: Any) -> str:
    text = _text(value)
    text = strip_lean_comments_and_strings(text)
    return re.sub(r"\s+", " ", text).strip()


def _statement(attempt: dict[str, Any]) -> str:
    for key in ("statement", "actual_statement", "theorem_statement", "target_statement", "proved_statement"):
        value = attempt.get(key)
        if isinstance(value, str) and value.strip():
            return _normalized_statement(value)
    return ""


def _intended_target(attempt: dict[str, Any]) -> str:
    for key in ("intended_target", "intended_target_statement", "target", "intended_statement"):
        value = attempt.get(key)
        if isinstance(value, str) and value.strip():
            return _normalized_statement(value)
    return ""


def _is_linear_nat_int_diagnostic(diagnostic: str) -> bool:
    lowered = diagnostic.lower()
    if "unsolved goals" not in lowered:
        return False
    if any(marker in lowered for marker in ("type mismatch", "unknown identifier", "elaboration")):
        return False
    if re.search(r"\b(?:div|mod|gcd|lcm|min|max|pow|sqrt)\b", lowered):
        return False
    if re.search(r"\b(?:List|Array|String|Bool|Prop|Type|Set|Option|Prod|Sum)\b", diagnostic):
        return False
    if any(character in diagnostic for character in "[]{}"):
        return False
    if re.search(r"[÷/%^]", diagnostic):
        return False
    # Multiplication is linear only when at least one side is a numeral or a
    # parenthesized numeral. This intentionally rejects products of variables.
    multiplication = re.sub(r"\([^()]*\d[^()]*\)|\b\d+\b", "0", diagnostic)
    if re.search(r"[A-Za-z_][A-Za-z0-9_'.]*\s*\*\s*[A-Za-z_(]", multiplication):
        return False
    if not re.search(r"\b(?:Nat|Int|ℕ|ℤ)\b", diagnostic):
        return False
    return True


def _action(
    attempt_id: Any,
    classification: str,
    confidence: float,
    reason: str,
    next_action: str,
    diagnostics: list[dict[str, str]],
) -> dict[str, Any]:
    return {
        "attempt_id": attempt_id,
        "classification": classification,
        "confidence": confidence,
        "reason": reason,
        "next_action": next_action,
        "diagnostics": diagnostics,
    }


def route_attempt(attempt: dict[str, Any]) -> dict[str, Any]:
    """Classify an attempt using only its local Lean and compiler evidence."""
    attempt_id = attempt.get("attempt_id", attempt.get("id"))
    blocks = _blocks(attempt)
    forbidden = find_forbidden_tokens(blocks)
    ran, succeeded, output = compiler_evidence(attempt)
    diagnostics = diagnostic_blocks(output)
    prior_diagnostics: list[dict[str, str]] = []
    for key in ("previous_diagnostics", "prior_diagnostics", "diagnostic_history"):
        value = attempt.get(key)
        if isinstance(value, str):
            prior_diagnostics.extend(diagnostic_blocks(value))
        elif isinstance(value, list):
            for item in value:
                if isinstance(item, str):
                    prior_diagnostics.extend(diagnostic_blocks(item))
                elif isinstance(item, dict):
                    text = item.get("normalized") or item.get("exact") or item.get("signature")
                    if isinstance(text, str):
                        prior_diagnostics.extend(diagnostic_blocks(text))

    if forbidden:
        tokens = ", ".join(sorted(forbidden))
        return _action(attempt_id, "reject", 1.0, f"Forbidden proof token(s): {tokens}.", "reject", diagnostics)

    current_signatures = [item["signature"] for item in diagnostics]
    prior_signatures = [item["signature"] for item in prior_diagnostics]
    current_counts = Counter(current_signatures)
    repeated = sorted(
        signature
        for signature, count in current_counts.items()
        if count > 1 or signature in set(prior_signatures)
    )
    if repeated:
        return _action(attempt_id, "escalate_to_leanstral", 0.98, "The same normalized compiler error occurred more than once.", "escalate_to_leanstral", diagnostics)

    joined = "\n".join(item["normalized"] for item in diagnostics)
    if re.search(r"\bunknown identifier\b", joined, re.IGNORECASE):
        return _action(attempt_id, "namespace_or_import_repair", 0.95, "Compiler reported an unknown identifier.", "namespace_or_import_repair", diagnostics)

    if re.search(r"application type mismatch|type mismatch[^\n]*application|application[^\n]*type mismatch|function expected at", joined, re.IGNORECASE):
        return _action(attempt_id, "type_projection_repair", 0.95, "Compiler reported an application type mismatch.", "type_projection_repair", diagnostics)

    linear = [item for item in diagnostics if _is_linear_nat_int_diagnostic(item["normalized"])]
    if linear:
        return _action(attempt_id, "try_omega", 0.9, "Unsolved goals appear to contain only Nat/Int linear arithmetic.", "try_omega", diagnostics)

    if re.search(r"\belaboration(?: error)?\b|\belab(?:oration)?\b|failed to elaborate", joined, re.IGNORECASE):
        return _action(attempt_id, "small_model_repair", 0.85, "Compiler reported an elaboration error.", "small_model_repair", diagnostics)

    if ran and succeeded is True:
        statement = _statement(attempt)
        intended = _intended_target(attempt)
        if statement and intended and statement != intended:
            return _action(attempt_id, "design_review", 0.9, "Compilation succeeded, but the proved statement differs from the intended target.", "design_review", diagnostics)
        return _action(attempt_id, "accept", 0.9, "Compiler succeeded and no higher-priority issue was found.", "accept", diagnostics)

    return _action(attempt_id, "unknown", 0.0, "No decisive compiler or artifact evidence is available.", "unknown", diagnostics)


classify_attempt = route_attempt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("attempts", type=Path, help="One attempt object or an extracted attempts JSON file")
    parser.add_argument("--output", type=Path, help="Write JSON here instead of stdout")
    args = parser.parse_args(argv)
    value = read_json(args.attempts)
    if isinstance(value, dict) and "attempts" in value:
        value = value["attempts"]
    attempts = value if isinstance(value, list) else [value]
    if any(not isinstance(attempt, dict) for attempt in attempts):
        raise ValueError("Expected an attempt object, an array of attempts, or an object containing attempts")
    actions = [route_attempt(attempt) for attempt in attempts]
    rendered = json.dumps(actions, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
