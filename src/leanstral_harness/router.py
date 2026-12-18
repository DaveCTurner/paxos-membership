"""Deterministic routing and conservative statement-fidelity checks."""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any, Mapping

from .compiler import CompilationResult
from .diagnostics import fingerprint_diagnostic
from .extraction import ExtractionResult
from .structural import StructuralResult, mask_non_code


@dataclass(frozen=True)
class Fidelity:
    status: str
    reason: str
    added_premises: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {"status": self.status, "reason": self.reason, "added_premises": self.added_premises}


_HEADER = re.compile(r"\b(?:theorem|lemma)\s+([A-Za-z_][\w'.]*)(.*?)(?=:=|\Z)", re.DOTALL)


def _header(code: str) -> tuple[str, str] | None:
    match = _HEADER.search(code)
    if match is None:
        return None
    return match.group(1), re.sub(r"\s+", " ", match.group(0)).strip()


def assess_fidelity(intended_theorem: str, candidate: str) -> Fidelity:
    """Compare theorem declaration headers, never proof bodies or prose.

    The intended theorem is the complete declaration through ``:=``.  An exact
    header match establishes statement fidelity only, not mathematical truth.
    A changed name, result type, or binder list is semantic drift.  Missing or
    unparseable declaration structure remains unknown and requires review.
    """
    intended_code = mask_non_code(intended_theorem)
    candidate_code = mask_non_code(candidate)
    intended = _header(intended_code)
    if intended is None or ":=" not in intended_code:
        return Fidelity("unknown", "intended theorem is not a complete declaration through :=")
    matching = _header(candidate_code)
    if matching is None or ":=" not in candidate_code:
        return Fidelity("unknown", "candidate has no complete theorem declaration through :=")
    declarations = list(_HEADER.finditer(candidate_code))
    same_name = [item for item in declarations if item.group(1) == intended[0]]
    if len(same_name) == 1:
        match = same_name[0]
        actual = (match.group(1), re.sub(r"\s+", " ", match.group(0)).strip())
    elif len(declarations) == 1:
        actual = matching
    else:
        return Fidelity("unknown", "candidate declaration name does not uniquely match the intended theorem")
    if actual == intended:
        return Fidelity("verified", "theorem name, binders, and result type match the intended declaration")
    intended_binders = intended[1].count("(")
    actual_binders = actual[1].count("(")
    return Fidelity(
        "drift",
        "candidate theorem declaration differs from the fixed intended theorem",
        added_premises=actual_binders > intended_binders,
    )


@dataclass(frozen=True)
class Decision:
    classification: str
    action: str
    confidence: float
    reason: str
    retry_budget_remaining: int
    evidence: list[str]
    diagnostic_fingerprints: list[str]

    def to_dict(self) -> dict[str, Any]:
        return {
            "classification": self.classification,
            "action": self.action,
            "confidence": self.confidence,
            "reason": self.reason,
            "retry_budget_remaining": self.retry_budget_remaining,
            "evidence": self.evidence,
            "diagnostic_fingerprints": self.diagnostic_fingerprints,
        }


_INSTRUCTIONS = {
    "unknown_identifier": "Correct only the missing identifier, namespace, or import using the fixed project context; remove unnecessary imports and return one complete replacement Lean block.",
    "application_type_mismatch": "Correct only the application, argument, or projection involved in the exact type mismatch; return one complete replacement Lean block.",
    "syntax_error": "Repair only the reported syntax while preserving the intended theorem; return one complete replacement Lean block.",
    "unsolved_arithmetic": "Try a local omega proof for the reported arithmetic goal; preserve the theorem and return one complete replacement Lean block.",
    "tactic_no_progress": "Replace only the tactic that made no progress using the reported goal state; return one complete replacement Lean block.",
    "other": "Resolve only the exact compiler diagnostic without changing the theorem or premises; return one complete replacement Lean block.",
}


def route_candidate(
    *,
    extraction: ExtractionResult,
    structural: StructuralResult,
    compilation: CompilationResult | None,
    fidelity: Fidelity,
    finish_reason: str | None,
    repeated_counts: Mapping[str, int],
    retries_remaining: int,
    responses_remaining: int,
    candidate_selected: bool = True,
) -> Decision:
    """Select a conservative action before the live loop executes it."""
    fingerprints = [fingerprint_diagnostic(item) for item in compilation.diagnostics] if compilation else []
    evidence = ["deterministic_rule"]

    def decision(classification: str, action: str, reason: str, *, confidence: float = 1.0) -> Decision:
        if action == "targeted_leanstral_retry":
            if retries_remaining <= 0:
                action = "stop"
                reason = "retry budget exhausted; " + reason
            elif responses_remaining <= 1:
                action = "stop"
                reason = "response budget exhausted; " + reason
        return Decision(classification, action, confidence, reason, retries_remaining, evidence, fingerprints)

    if not structural.accepted:
        tokens = ", ".join(sorted({finding.token for finding in structural.findings}))
        return decision("forbidden_construct", "targeted_leanstral_retry", f"forbidden construct: {tokens}")
    if finish_reason == "length" or any(issue.kind == "truncated" for issue in extraction.issues):
        return decision("response_truncated", "targeted_leanstral_retry", "model response or Lean fence was truncated")
    if finish_reason not in {None, "stop"}:
        return decision("malformed_extraction", "targeted_leanstral_retry", "model response has an incomplete or filtered finish reason")
    if not candidate_selected or extraction.issues:
        return decision("malformed_extraction", "targeted_leanstral_retry", "response does not contain exactly one complete Lean block")
    if compilation is None:
        return decision("compiler_not_run", "stop", "candidate was not compiled")
    if compilation.success:
        if fidelity.status == "drift":
            return decision("semantic_drift", "reject_and_stop", fidelity.reason)
        return decision(
            "compilation_success",
            "accept_semantic_review_pending",
            "compilation succeeded; mathematical correctness remains unverified",
        )
    errors = [item for item in compilation.diagnostics if item.severity == "error"]
    if any(repeated_counts.get(fingerprint_diagnostic(item), 0) >= 1 for item in errors):
        return decision("repeated_diagnostic", "stop_for_design_review", "same diagnostic fingerprint observed twice")
    if not errors:
        return decision("compiler_failed_without_diagnostic", "targeted_leanstral_retry", "compiler failed without a structured error diagnostic")
    categories = {item.category for item in errors}
    category = next(iter(categories)) if len(categories) == 1 else "other"
    reason = errors[0].message
    return decision(category, "targeted_leanstral_retry", reason)


def retry_instruction(classification: str) -> str:
    if classification == "forbidden_construct":
        return "Replace the complete candidate without sorry, admit, native_decide, or axiom declarations; return one complete Lean block."
    if classification in {"response_truncated", "malformed_extraction"}:
        return "Return only the missing complete Lean candidate in one fenced block, using a smaller output target."
    return _INSTRUCTIONS.get(classification, _INSTRUCTIONS["other"])


def infrastructure_decision(ready: bool, *, retries_remaining: int = 0) -> Decision:
    if ready:
        return Decision("transport_ready", "call_model", 1.0, "model endpoint is ready", retries_remaining, ["models_endpoint"], [])
    return Decision("transport_not_ready", "wait", 1.0, "model endpoint is not ready; no pod lifecycle action is permitted", retries_remaining, ["models_endpoint"], [])
