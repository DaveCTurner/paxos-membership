"""Verify the replay harness against known historical Leanstral facts.

This is the regression contract for the prior art.  It checks that extraction
and routing reproduce specific documented distinctions: a removed transitivity
field, a misused total-order projection, a hidden ``sorry``, a semantically
strengthened theorem, and the difference between exact and equivalent compiler
feedback.  A passing build is not treated as proof unless these historical
distinctions survive.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from typing import Any

from . import read_json, write_json


def _attempt_map(document: dict[str, Any] | list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    rows = document.get("attempts", []) if isinstance(document, dict) else document
    return {row["attempt_id"]: row for row in rows if "attempt_id" in row}


def _code(attempt: dict[str, Any]) -> str:
    return "\n".join(block.get("code", "") for block in attempt.get("lean_blocks", []))


def _order_block(source: str) -> str:
    match = re.search(r"structure\s+Order\s*:\s*Prop\s+where(.*?)(?=\n\s*(?:def|theorem|structure|end)\b)", source, re.DOTALL)
    return match.group(0) if match else ""


def validate(document: dict[str, Any] | list[dict[str, Any]]) -> dict[str, Any]:
    attempts = _attempt_map(document)
    checks: list[dict[str, Any]] = []

    def check(name: str, passed: bool, evidence: str) -> None:
        checks.append({"name": name, "passed": bool(passed), "evidence": evidence})

    a1 = attempts.get("attempt1_synod_minimal", {})
    a1_code = _code(a1)
    a1_order = _order_block(a1_code)
    a1_compiler = a1.get("compiler_result") or {}
    check("attempt1 removed trans from Order", "trans" not in a1_order, a1_order[:240])
    check("attempt1 retains total in Order", "total" in a1_order, a1_order[:240])
    check("attempt1 misapplies ho.total", "ho.total _ _ _" in a1_code or "ho.total b' b2" in a1_code, "ho.total application present")
    check("attempt1 failed to compile", a1_compiler.get("exit_code") == 1, str(a1_compiler.get("exit_code")))
    check("attempt1 diagnostic names ho.total", "ho.total" in (a1_compiler.get("diagnostics") or ""), "diagnostic contains ho.total")

    a5 = attempts.get("attempt5_bounded_maximum", {})
    check("attempt5 contains sorry", "sorry" in (a5.get("forbidden_tokens") or {}), str(a5.get("forbidden_tokens")))
    check("attempt5 compiler was run", bool(a5.get("compiler_ran")), str(a5.get("compiler_ran")))

    a2 = attempts.get("attempt2_quorum_choice", {})
    a2_code = _code(a2)
    check("attempt2 compiled", (a2.get("compiler_result") or {}).get("exit_code") == 0, str((a2.get("compiler_result") or {}).get("exit_code")))
    check("attempt2 has S6 premise", "def S6" in a2_code and "s6 : S.S6" in a2_code, "S6 definition and Inv field present")
    check("attempt2 S6 is quorum implies proposed", bool(re.search(r"def\s+S6[\s\S]{0,220}→\s*S\.proposed\s+b", a2_code)), "S6 quorum-to-proposed shape")

    repair2 = attempts.get("repair2_round1", {})
    repair2_code = _code(repair2)
    check("corrected quorum-choice compiled", (repair2.get("compiler_result") or {}).get("exit_code") == 0, str((repair2.get("compiler_result") or {}).get("exit_code")))
    check("corrected quorum-choice removed S6 premise", "def S6" not in repair2_code and "s6 : S.S6" not in repair2_code, "no S6 premise")
    check("corrected quorum-choice proves prop_of_quorum locally", "prop_of_quorum" in repair2_code, "local prop_of_quorum present")

    feedback = a1.get("diagnostic_feedback_summary") or {}
    if not feedback and isinstance(a1.get("diagnostic_feedback"), dict):
        feedback = a1["diagnostic_feedback"]
    if not feedback and isinstance(a1.get("diagnostic_feedback"), list):
        kinds = {item.get("kind") for item in a1["diagnostic_feedback"] if isinstance(item, dict)}
        feedback = {"exact_sent": "exact" in kinds, "equivalent_sent": "equivalent" in kinds}
    check("attempt1 exact diagnostic was not sent back", feedback.get("exact_sent") is False, str(feedback))
    check("attempt1 equivalent diagnostic was sent later", feedback.get("equivalent_sent") is True, str(feedback))

    repair2_prompt = repair2.get("prompt", "")
    check("later prompt contains semantic correction", "unnecessary invariant" in repair2_prompt.lower() or "added s6" in repair2_prompt.lower(), "repair2 prompt")
    exact_diagnostic = (a1_compiler.get("diagnostics") or "").strip()
    check("later prompt lacks attempt1 exact diagnostic", bool(exact_diagnostic) and exact_diagnostic not in repair2_prompt, "exact diagnostic absent")

    return {"passed": all(row["passed"] for row in checks), "checks": checks}


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("attempts", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    result = validate(read_json(args.attempts))
    if args.output:
        write_json(args.output, result)
    print(json.dumps(result, indent=2, ensure_ascii=False))
    raise SystemExit(0 if result["passed"] else 1)


if __name__ == "__main__":
    main()
