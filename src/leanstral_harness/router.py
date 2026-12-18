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
_NAMESPACE = re.compile(r"\bnamespace\s+([A-Za-z_][\w.]*)")


def _normalized_header(match: re.Match[str]) -> str:
    return re.sub(r"\s+", " ", match.group(0)).strip()


def _has_proof(code: str, match: re.Match[str]) -> bool:
    return code[match.end() :].lstrip().startswith(":=")


def _local_name(name: str) -> str:
    return name.rsplit(".", 1)[-1]


def _signature(header: str, name: str) -> str:
    return header[header.index(name) + len(name) :].strip()


def _leading_binders(header: str, name: str) -> list[str]:
    rest = _signature(header, name)
    binders: list[str] = []
    while rest.startswith(("{", "(")):
        opening = rest[0]
        closing = "}" if opening == "{" else ")"
        depth = 0
        end = None
        for index, character in enumerate(rest):
            if character == opening:
                depth += 1
            elif character == closing:
                depth -= 1
                if depth == 0:
                    end = index + 1
                    break
        if end is None:
            break
        binders.append(rest[:end])
        rest = rest[end:].strip()
    return binders


def assess_fidelity(
    intended_theorem: str,
    candidate: str,
    *,
    fixed_source: str | None = None,
) -> Fidelity:
    """Compare theorem declarations, never proof bodies or prose.

    ``fixed_source`` supplies the authoritative imports, definitions, and
    declaration. Without it, ``intended_theorem`` must itself contain the full
    declaration through ``:=``. An exact name/binder/conclusion match establishes
    statement fidelity only, not mathematical truth. Missing or unparseable fixed
    structure remains unknown and requires review.
    """
    candidate_code = mask_non_code(candidate)
    complete = [match for match in _HEADER.finditer(candidate_code) if _has_proof(candidate_code, match)]
    if not complete:
        return Fidelity("unknown", "candidate has no complete theorem declaration through :=")

    if fixed_source is None:
        intended_code = mask_non_code(intended_theorem)
        intended_match = _HEADER.search(intended_code)
        if intended_match is None or not _has_proof(intended_code, intended_match):
            return Fidelity("unknown", "intended theorem is not a complete declaration through :=")
        intended_name = intended_match.group(1)
        allowed_names = {intended_name}
    else:
        fixed_code = mask_non_code(fixed_source)
        local = _local_name(intended_theorem.strip())
        fixed_matches = [match for match in _HEADER.finditer(fixed_code) if _local_name(match.group(1)) == local]
        if len(fixed_matches) != 1:
            return Fidelity("unknown", "fixed source does not contain one parseable theorem declaration")
        intended_match = fixed_matches[0]
        intended_name = intended_match.group(1)
        allowed_names = {intended_name, local, intended_theorem.strip()}
        namespace = _NAMESPACE.search(fixed_code)
        if namespace is not None:
            allowed_names.add(f"{namespace.group(1)}.{local}")

    intended_header = _normalized_header(intended_match)
    local = _local_name(intended_name)
    same_name = [match for match in complete if _local_name(match.group(1)) == local]
    if len(same_name) == 1:
        actual_match = same_name[0]
    elif len(complete) == 1:
        actual_match = complete[0]
    else:
        return Fidelity("unknown", "candidate declaration name does not uniquely match the fixed theorem")
    actual_name = actual_match.group(1)
    actual_header = _normalized_header(actual_match)
    if actual_name in allowed_names and _signature(actual_header, actual_name) == _signature(intended_header, intended_name):
        return Fidelity("verified", "theorem name, binders, and result type match the fixed declaration")

    intended_binders = _leading_binders(intended_header, intended_name)
    actual_binders = _leading_binders(actual_header, actual_name)
    added_premises = len(actual_binders) > len(intended_binders) or any(
        binder not in intended_binders for binder in actual_binders
    )
    return Fidelity(
        "drift",
        "candidate theorem declaration differs from the fixed intended theorem",
        added_premises=added_premises,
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
    "repeated_diagnostic": "This exact compiler error occurred on the previous attempt too. Do not repeat the same proof line or argument order; change the approach and return one complete replacement Lean block.",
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
        return decision("repeated_diagnostic", "targeted_leanstral_retry", "diagnostic repeated; change the proof approach instead of repeating the same line")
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
