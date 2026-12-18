"""Evaluate the deterministic router against historical proof attempts.

This is the wargame layer: for each reconstructed attempt, compare what the
rollout and local artifacts prove, what the router would do, and what actually
happened.  Optional recompilation refreshes compiler evidence while keeping
rollouts and production sources read-only.  Unknown history remains ``unknown``
rather than being inferred.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from . import find_forbidden_tokens, read_json
from .router import _blocks, compiler_evidence, route_attempt


def load_attempts(path: str | Path) -> list[dict[str, Any]]:
    value = read_json(Path(path))
    if isinstance(value, dict):
        value = value.get("attempts")
    if not isinstance(value, list) or any(not isinstance(item, dict) for item in value):
        raise ValueError("Expected a JSON array of attempts or an object containing an attempts array")
    return value


def _recompile(attempt: dict[str, Any], project_root: str | Path) -> dict[str, Any]:
    from .lean_checker import check_lean

    imports = attempt.get("imports")
    report = check_lean(
        attempt,
        imports=imports if isinstance(imports, list) else None,
        project_root=project_root,
    )
    results = report.get("results", []) if isinstance(report, dict) else []
    output_parts: list[str] = []
    for result in results:
        for key in ("stdout", "stderr"):
            value = result.get(key, "")
            if isinstance(value, str) and value and value not in output_parts:
                output_parts.append(value)
    ran = bool(results)
    succeeded: bool | None = None
    if results and all(isinstance(result.get("exit_code"), int) for result in results):
        succeeded = all(result["exit_code"] == 0 for result in results)
    return {
        "ran": ran,
        "success": succeeded,
        "output": "\n".join(output_parts),
        "results": results,
    }


def _actual_action(attempt: dict[str, Any]) -> tuple[str, Any]:
    for key in ("actual_action", "action"):
        if isinstance(attempt.get(key), str) and attempt[key].strip():
            return attempt[key].strip(), {key: attempt[key]}
    for key in ("extraction_evidence", "action_evidence", "actual_action_evidence"):
        evidence = attempt.get(key)
        if isinstance(evidence, dict):
            for action_key in ("actual_action", "action", "next_action"):
                value = evidence.get(action_key)
                if isinstance(value, str) and value.strip():
                    return value.strip(), {key: evidence}
        elif isinstance(evidence, list):
            for item in evidence:
                if isinstance(item, dict):
                    for action_key in ("actual_action", "action", "next_action"):
                        value = item.get(action_key)
                        if isinstance(value, str) and value.strip():
                            return value.strip(), {key: item}
    return "unknown", None


def _outcome(ran: bool, succeeded: bool | None) -> str:
    if not ran:
        return "not_run"
    if succeeded is True:
        return "success"
    if succeeded is False:
        return "failure"
    return "unknown"


def evaluate_attempt(attempt: dict[str, Any], project_root: str | Path | None = None) -> dict[str, Any]:
    blocks = _blocks(attempt)
    forbidden = find_forbidden_tokens(blocks)
    ran, succeeded, _ = compiler_evidence(attempt)
    compiler_result = attempt.get("compiler_result")
    recompiled = False
    if project_root is not None and (not ran or succeeded is None):
        compiler_result = _recompile(attempt, project_root)
        recompiled = True

    routed_attempt = dict(attempt)
    if recompiled:
        routed_attempt["compiler_result"] = compiler_result
        ran, succeeded, _ = compiler_evidence(routed_attempt)

    router = route_attempt(routed_attempt)
    actual_action, action_evidence = _actual_action(attempt)
    actual_outcome = _outcome(ran, succeeded)
    rollout_says = attempt.get("rollout_says", attempt.get("response"))
    evidence = {
        "compiler_ran": ran,
        "actual_outcome": actual_outcome,
        "recompiled": recompiled,
        "forbidden_tokens": forbidden,
        "diagnostics": router["diagnostics"],
    }
    return {
        "attempt_id": attempt.get("attempt_id", attempt.get("id")),
        "prompt": attempt.get("prompt", ""),
        "response": attempt.get("response", ""),
        "usage": attempt.get("usage", {}),
        "duration_seconds": attempt.get("duration_seconds"),
        "lean_blocks": len(blocks),
        "had_sorry": "sorry" in forbidden,
        "forbidden_tokens": forbidden,
        "compiler_ran": ran,
        "compiler_result": compiler_result,
        "proof_complete": (succeeded is True and not forbidden) if ran else "unknown",
        "actual_outcome": actual_outcome,
        "actual_action": actual_action,
        "router_class": router["classification"],
        "router_action": router["next_action"],
        "router_correct": actual_action == router["next_action"] if actual_action != "unknown" else None,
        "diagnostic_feedback": attempt.get("diagnostic_feedback", []),
        "diagnostic_feedback_summary": attempt.get("diagnostic_feedback_summary", {}),
        "rollout_says": {
            "response": rollout_says,
            "explicit_action_evidence": action_evidence,
        },
        "artifacts_prove": evidence,
        "router_would_do": router,
        "actually_happened": {
            "actual_action": actual_action,
            "evidence": action_evidence,
        },
    }


def evaluate_attempts(
    attempts: list[dict[str, Any]], project_root: str | Path | None = None
) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    prior_diagnostics: list[str] = []
    for attempt in attempts:
        enriched = dict(attempt)
        enriched["previous_diagnostics"] = prior_diagnostics
        result = evaluate_attempt(enriched, project_root=project_root)
        results.append(result)
        prior_diagnostics.extend(item.get("exact", "") for item in result["router_would_do"].get("diagnostics", []))
    return results


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("attempts", type=Path, help="Extracted attempts JSON")
    parser.add_argument("--project-root", type=Path, help="Recompile missing historical evidence in this Lean project")
    parser.add_argument("--output", type=Path, help="Write JSON here instead of stdout")
    args = parser.parse_args(argv)

    results = evaluate_attempts(load_attempts(args.attempts), project_root=args.project_root)
    rendered = json.dumps(results, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
