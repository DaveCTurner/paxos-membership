from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from leanstral_harness.cli import main
from leanstral_harness.compiler import compile_candidate
from leanstral_harness.diagnostics import Diagnostic, fingerprint_diagnostic, parse_diagnostics
from leanstral_harness.extraction import extract_response
from leanstral_harness.persistence import Attempt, save_attempt
from leanstral_harness.structural import check_axiom_audit, check_structure
from leanstral_harness.tasks import TaskValidationError, load_task, validate_task


REPO = Path(__file__).resolve().parents[3]


class ScratchTest(unittest.TestCase):
    def setUp(self) -> None:
        scratch = REPO / ".tmp"
        scratch.mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(prefix="leanstral-test-", dir=scratch)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)


class TaskTests(ScratchTest):
    def document(self) -> dict:
        return {
            "task_id": "reachability",
            "intended_theorem": "theorem agreement : True := by trivial",
            "initial_prompt": "Prove the fixed theorem.",
            "retry_budget": 2,
            "response_budget": 3,
            "project_root": str(self.root),
        }

    def test_load_valid_task_and_resolve_relative_root(self) -> None:
        path = self.root / "task.json"
        document = self.document()
        document["project_root"] = "."
        path.write_text(json.dumps(document), encoding="utf-8")
        task = load_task(path)
        self.assertEqual(task.task_id, "reachability")
        self.assertEqual(task.project_root, self.root.resolve())
        self.assertEqual(task.retry_budget, 2)

    def test_reject_missing_fields(self) -> None:
        with self.assertRaisesRegex(TaskValidationError, "intended_theorem"):
            validate_task({})

    def test_reject_blank_text_and_non_directory_root(self) -> None:
        for field in ("task_id", "intended_theorem", "initial_prompt"):
            document = self.document()
            document[field] = "  "
            with self.subTest(field=field), self.assertRaises(TaskValidationError):
                validate_task(document)
        document = self.document()
        document["project_root"] = str(self.root / "absent")
        with self.assertRaisesRegex(TaskValidationError, "not a directory"):
            validate_task(document)

    def test_reject_boolean_negative_and_non_integer_budgets(self) -> None:
        for field in ("retry_budget", "response_budget"):
            for value in (True, -1, 1.5, "2"):
                document = self.document()
                document[field] = value
                with self.subTest(field=field, value=value), self.assertRaises(TaskValidationError):
                    validate_task(document)

    def test_invalid_json_has_clear_error(self) -> None:
        path = self.root / "bad.json"
        path.write_text("{", encoding="utf-8")
        with self.assertRaisesRegex(TaskValidationError, "invalid task JSON"):
            load_task(path)


class ExtractionTests(unittest.TestCase):
    def test_preserves_order_exact_text_and_ignores_other_languages(self) -> None:
        response = (
            "prose\n```lean\n  theorem a := by\n  trivial\n```\n"
            "```python\nprint('not lean')\n```\n"
            "```lean4\ntheorem b := by trivial\n```\n"
            "```\ntheorem c := by trivial\n```\n"
        )
        result = extract_response(response)
        self.assertEqual([block.language for block in result.blocks], ["lean", "lean4", ""])
        self.assertEqual(result.blocks[0].text, "  theorem a := by\n  trivial")
        self.assertEqual(result.blocks[1].text, "theorem b := by trivial")
        self.assertEqual(result.blocks[2].text, "theorem c := by trivial")
        self.assertEqual([block.index for block in result.blocks], [0, 1, 2])
        self.assertFalse(result.has_issues)

    def test_exact_text_is_a_substring_and_crlf_is_preserved(self) -> None:
        response = "before\r\n```LEAN4\r\nline 1\r\nline 2\r\n```\r\nafter"
        block = extract_response(response).blocks[0]
        self.assertEqual(block.text, "line 1\r\nline 2")
        self.assertEqual(response[block.start : block.end], block.text)

    def test_multiple_blocks_are_not_concatenated(self) -> None:
        result = extract_response("```lean\npartial one\n```\n```lean\npartial two\n```")
        self.assertEqual(len(result.blocks), 2)
        self.assertNotIn("partial one", result.blocks[1].text)

    def test_unterminated_block_is_explicit_and_not_whole_response(self) -> None:
        response = "```lean\ntheorem truncated"
        result = extract_response(response, whole_response=True)
        self.assertEqual(result.blocks, [])
        self.assertEqual([issue.kind for issue in result.issues], ["truncated"])
        self.assertFalse(result.whole_response_candidate)

    def test_mismatched_fence_is_malformed(self) -> None:
        result = extract_response("```lean\ntheorem x\n~~~\n")
        self.assertEqual(result.blocks, [])
        self.assertEqual(result.issues[0].kind, "malformed")

    def test_no_block_is_explicit(self) -> None:
        result = extract_response("Only prose.")
        self.assertEqual(result.blocks, [])
        self.assertEqual(result.issues[0].kind, "no_block")

    def test_whole_response_requires_explicit_request(self) -> None:
        self.assertEqual(extract_response("theorem x").blocks, [])
        result = extract_response("theorem x", whole_response=True)
        self.assertTrue(result.whole_response_candidate)
        self.assertEqual(result.blocks[0].text, "theorem x")
        self.assertEqual(result.issues, [])

    def test_unrelated_fence_prevents_whole_response_fallback(self) -> None:
        result = extract_response("```python\npass\n```", whole_response=True)
        self.assertEqual(result.blocks, [])
        self.assertEqual(result.issues[0].kind, "no_block")

    def test_longer_fences_and_tilde_fences(self) -> None:
        response = "~~~~lean\n```` inside\n~~~~\n````lean\ntheorem x\n`````"
        result = extract_response(response)
        self.assertEqual([block.text for block in result.blocks], ["```` inside", "theorem x"])


class StructuralTests(unittest.TestCase):
    def test_rejects_each_forbidden_construct(self) -> None:
        for source in ("sorry", "by admit", "native_decide", "axiom hidden : True"):
            with self.subTest(source=source):
                result = check_structure(source)
                self.assertFalse(result.accepted)
                self.assertEqual(len(result.findings), 1)

    def test_comments_strings_and_identifier_substrings_are_inert(self) -> None:
        source = (
            '/- sorry admit native_decide axiom nested /- sorry -/ -/\n'
            '-- axiom\n'
            'def text := "sorry axiom native_decide"\n'
            'def sorryHelper := 1\n'
        )
        self.assertTrue(check_structure(source).accepted)

    def test_finding_has_location_and_excerpt(self) -> None:
        finding = check_structure("-- ok\nby sorry").findings[0]
        self.assertEqual((finding.line, finding.column), (2, 4))
        self.assertEqual(finding.excerpt, "by sorry")

    def test_sorry_ax_audit(self) -> None:
        self.assertTrue(check_axiom_audit("'example' depends on axioms: [sorryAx]"))
        self.assertFalse(check_axiom_audit("'example' depends on axioms: [propext, Quot.sound]"))


class DiagnosticTests(unittest.TestCase):
    def test_parse_structured_fields_and_source_excerpt(self) -> None:
        source = "theorem example : True :=\n  bogus\n"
        output = f"{self_path()}:2:3: error: unknown identifier 'bogus'\n"
        diagnostic = parse_diagnostics(output, source=source)[0]
        self.assertEqual(diagnostic.severity, "error")
        self.assertEqual(diagnostic.file, self_path())
        self.assertEqual((diagnostic.line, diagnostic.column), (2, 3))
        self.assertEqual(diagnostic.message, "unknown identifier 'bogus'")
        self.assertEqual(diagnostic.excerpt, "  bogus")
        self.assertEqual(diagnostic.category, "unknown_identifier")

    def test_parse_exact_observed_coded_unknown_identifier(self) -> None:
        source = "theorem Reachability.acceptorView_reports (h : Reachability.acceptorView_reports) : True := by"
        output = "Candidate.lean:1:47: error(lean.unknownIdentifier): Unknown identifier `Reachability.acceptorView_reports`\n"
        diagnostic = parse_diagnostics(output, source=source)[0]
        self.assertEqual(diagnostic.severity, "error")
        self.assertEqual(diagnostic.code, "lean.unknownIdentifier")
        self.assertEqual(diagnostic.file, "Candidate.lean")
        self.assertEqual((diagnostic.line, diagnostic.column), (1, 47))
        self.assertEqual(diagnostic.message, "Unknown identifier `Reachability.acceptorView_reports`")
        self.assertEqual(diagnostic.excerpt, source)
        self.assertEqual(diagnostic.category, "unknown_identifier")

    def test_parse_coded_warning_and_info(self) -> None:
        diagnostics = parse_diagnostics(
            "X.lean:2:3: warning(lean.unusedVariable): unused variable `x`\n"
            "X.lean:4:5: info(lean.tacticInfo): tactic information\n"
        )
        self.assertEqual([item.code for item in diagnostics], ["lean.unusedVariable", "lean.tacticInfo"])
        self.assertEqual([item.severity for item in diagnostics], ["warning", "info"])

    def test_coded_multiline_diagnostic_preserves_message_and_excerpt(self) -> None:
        fixture = Path(__file__).with_name("fixtures") / "coded_application_type_mismatch.txt"
        source = "\n" * 4 + "  Nat.succ (List.length xs)\n"
        diagnostic = parse_diagnostics(fixture.read_text(), source=source)[0]
        self.assertEqual(diagnostic.code, "lean.applicationMismatch")
        self.assertEqual(diagnostic.message, "application type mismatch")
        self.assertEqual(diagnostic.category, "application_type_mismatch")
        self.assertEqual(diagnostic.excerpt, "  Nat.succ (List.length xs)")

    def test_coded_and_plain_forms_have_same_fingerprint(self) -> None:
        source = "  bogus\n"
        coded = parse_diagnostics("X.lean:1:2: error(lean.unknownIdentifier): unknown identifier 'bogus'\n", source=source)[0]
        plain = parse_diagnostics("X.lean:9:4: error: unknown identifier 'bogus'\n", source=source)[0]
        self.assertEqual(fingerprint_diagnostic(coded), fingerprint_diagnostic(plain))

    def test_code_classifies_unknown_identifier_without_message_keyword(self) -> None:
        diagnostic = parse_diagnostics("X.lean:1:0: error(lean.unknownIdentifier): `bogus` was not found\n")[0]
        self.assertEqual(diagnostic.category, "unknown_identifier")

    def test_parse_without_column_and_fallback_excerpt(self) -> None:
        output = "Foo.lean:8: warning: declaration uses 'sorry'\n  theorem x := sorry\n"
        diagnostic = parse_diagnostics(output)[0]
        self.assertEqual(diagnostic.column, 0)
        self.assertEqual(diagnostic.excerpt, "  theorem x := sorry")

    def test_parse_ignores_unstructured_output(self) -> None:
        self.assertEqual(parse_diagnostics("Build completed successfully\n"), [])

    def test_classification(self) -> None:
        cases = {
            "unknown constant `Nat.foo`": "unknown_identifier",
            "object file '/project/Mathlib.olean' of module Mathlib does not exist": "unknown_identifier",
            "application type mismatch": "application_type_mismatch",
            "parse error: expected 'by'": "syntax_error",
            "tactic made no progress": "tactic_no_progress",
            "unsolved goals; try omega": "unsolved_arithmetic",
        }
        for message, expected in cases.items():
            with self.subTest(message=message):
                self.assertEqual(parse_diagnostics(f"X.lean:1:0: error: {message}")[0].category, expected)

    def test_fingerprint_normalizes_positions_path_and_spacing(self) -> None:
        first = Diagnostic("error", "/one/X.lean", 2, 3, "unknown   identifier 'foo'", "", "unknown_identifier")
        moved = Diagnostic("error", "/another/X.lean", 99, 10, "unknown identifier 'foo'", "", "unknown_identifier")
        self.assertEqual(fingerprint_diagnostic(first), fingerprint_diagnostic(moved))

    def test_fingerprint_normalizes_embedded_paths(self) -> None:
        first = Diagnostic("error", "X.lean", 1, 0, "object file '/one/Mathlib.olean' of module Mathlib does not exist", "", "unknown_identifier")
        moved = Diagnostic("error", "X.lean", 9, 4, "object file '/two/Mathlib.olean' of module Mathlib does not exist", "", "unknown_identifier")
        self.assertEqual(fingerprint_diagnostic(first), fingerprint_diagnostic(moved))

    def test_fingerprint_retains_category_and_identifiers(self) -> None:
        base = Diagnostic("error", "X.lean", 2, 3, "unknown identifier 'foo'", "", "unknown_identifier")
        for other in (
            Diagnostic("error", "X.lean", 2, 3, "unknown identifier 'bar'", "", "unknown_identifier"),
            Diagnostic("error", "X.lean", 2, 3, "unknown identifier 'foo'", "", "other"),
            Diagnostic("warning", "X.lean", 2, 3, "unknown identifier 'foo'", "", "unknown_identifier"),
        ):
            self.assertNotEqual(fingerprint_diagnostic(base), fingerprint_diagnostic(other))


class CompilerTests(ScratchTest):
    def test_fake_runner_captures_command_source_output_and_cleans_temporary(self) -> None:
        observed = {}

        def runner(command, **kwargs):
            path = Path(command[-1])
            observed.update(command=command, cwd=kwargs["cwd"], source=path.read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(command, 1, stdout=f"{path}:1:7: error: application type mismatch\n", stderr="lake warning")

        ticks = iter((10.0, 10.25))
        result = compile_candidate("exact source\n", self.root, runner=runner, clock=lambda: next(ticks))
        self.assertEqual(observed["command"][:3], ["lake", "env", "lean"])
        self.assertEqual(observed["cwd"], self.root.resolve())
        self.assertEqual(observed["source"], "exact source\n")
        self.assertEqual(result.command, observed["command"])
        self.assertEqual(result.exit_code, 1)
        self.assertEqual(result.stderr, "lake warning")
        self.assertEqual(result.duration_seconds, 0.25)
        self.assertEqual(result.diagnostics[0].excerpt, "exact source")
        self.assertFalse(result.success)
        self.assertFalse(Path(result.candidate_path).exists())

    def test_default_runner_forwards_check_once(self) -> None:
        completed = subprocess.CompletedProcess(["lake", "env", "lean", "Candidate.lean"], 0, "", "")
        with patch("leanstral_harness.compiler.subprocess.run", return_value=completed) as run:
            result = compile_candidate("theorem x : True := by trivial", self.root, clock=lambda: 1.0)
        self.assertTrue(result.success)
        self.assertEqual(run.call_count, 1)
        self.assertIs(run.call_args.kwargs["check"], False)

    def test_success_has_no_diagnostics(self) -> None:
        result = compile_candidate(
            "theorem x : True := by trivial",
            self.root,
            runner=lambda command, **kwargs: subprocess.CompletedProcess(command, 0, "", ""),
            clock=lambda: 1.0,
        )
        self.assertTrue(result.success)
        self.assertEqual(result.duration_seconds, 0.0)
        self.assertEqual(result.diagnostics, [])

    def test_timeout_is_recorded(self) -> None:
        def runner(command, **kwargs):
            raise subprocess.TimeoutExpired(command, kwargs["timeout"], output=b"partial stdout")

        result = compile_candidate("x", self.root, runner=runner, clock=lambda: 1.0)
        self.assertEqual(result.exit_code, 124)
        self.assertEqual(result.stdout, "partial stdout")
        self.assertIn("timed out", result.stderr)

    def test_missing_executable_is_recorded(self) -> None:
        def runner(command, **kwargs):
            raise FileNotFoundError("lake not found")

        result = compile_candidate("x", self.root, runner=runner, clock=lambda: 1.0)
        self.assertEqual(result.exit_code, 127)
        self.assertIn("lake not found", result.stderr)

    def test_reject_path_traversal_filename(self) -> None:
        with self.assertRaises(ValueError):
            compile_candidate("x", self.root, filename="../Candidate.lean")


def self_path() -> str:
    return "/project/lean/Candidate.lean"


class PersistenceTests(ScratchTest):
    def attempt(self) -> Attempt:
        response = "```lean\ntheorem example : True := by trivial\n```"
        extraction = extract_response(response)
        structural = check_structure(extraction.blocks[0].text)
        compiler = compile_candidate(
            extraction.blocks[0].text,
            self.root,
            runner=lambda command, **kwargs: subprocess.CompletedProcess(command, 0, "", ""),
            clock=lambda: 5.0,
        )
        return Attempt(
            attempt_id="attempt-1",
            parent_id=None,
            task_id="reachability",
            intended_theorem="theorem example : True",
            prompt_messages=[{"role": "user", "content": "Prove it."}],
            raw_response=response,
            extracted_lean_blocks=[block.to_dict() for block in extraction.blocks],
            extraction_issues=[issue.to_dict() for issue in extraction.issues],
            model="Leanstral",
            usage={"prompt_tokens": 10, "completion_tokens": 4, "total_tokens": 14},
            candidate_file_path=compiler.candidate_path,
            compiler=compiler,
            router={"classification": "compiles", "action": "semantic_review", "confidence": 1.0, "reason": "exit zero", "retry_budget_remaining": 1, "evidence": ["compiler"]},
            retry_number=0,
            repeated_diagnostic_count=0,
            semantic_review={"status": "not_performed"},
            final_disposition="compiled_pending_semantic_review",
            structural_checks=structural,
        )

    def test_json_and_markdown_contain_all_required_fields(self) -> None:
        attempt = self.attempt()
        json_path, markdown_path = save_attempt(attempt, self.root / "attempts")
        value = json.loads(json_path.read_text(encoding="utf-8"))
        required = {
            "attempt_id", "parent_id", "task_id", "intended_theorem", "prompt_messages",
            "raw_response", "extracted_lean_blocks", "model", "usage", "candidate_file_path",
            "compiler", "router_classification", "router_action", "retry_number",
            "repeated_diagnostic_count", "semantic_review", "final_disposition",
        }
        self.assertTrue(required.issubset(value))
        for key in ("command", "exit_code", "stdout", "stderr", "duration_seconds"):
            self.assertIn(key, value["compiler"])
        markdown = markdown_path.read_text(encoding="utf-8")
        for text in ("attempt-1", "reachability", "Prove it.", "Raw model response", "theorem example", "lake env lean", "compiled_pending_semantic_review", "not_performed"):
            self.assertIn(text, markdown)

    def test_json_round_trip(self) -> None:
        attempt = self.attempt()
        json_path, _ = save_attempt(attempt, self.root / "attempts")
        restored = Attempt.from_dict(json.loads(json_path.read_text(encoding="utf-8")))
        self.assertEqual(restored.to_dict(), attempt.to_dict())

    def test_diagnostic_code_json_round_trip(self) -> None:
        attempt = self.attempt()
        value = attempt.to_dict()
        value["compiler"]["diagnostics"] = [Diagnostic(
            "error", "Candidate.lean", 1, 47,
            "Unknown identifier `Reachability.acceptorView_reports`", "theorem x",
            "unknown_identifier", "lean.unknownIdentifier",
        ).to_dict()]
        restored = Attempt.from_dict(value)
        json_path, _ = save_attempt(restored, self.root / "coded-attempt")
        reloaded = Attempt.from_dict(json.loads(json_path.read_text()))
        self.assertEqual(reloaded.compiler.diagnostics[0].code, "lean.unknownIdentifier")
        self.assertEqual(reloaded.to_dict(), restored.to_dict())
        legacy = dict(value["compiler"]["diagnostics"][0])
        del legacy["code"]
        self.assertIsNone(Diagnostic(**legacy).code)

    def test_unsafe_attempt_id_cannot_escape_output_directory(self) -> None:
        with self.assertRaises(ValueError):
            Attempt(**{**self.attempt().__dict__, "attempt_id": "../escape"})

    def test_router_requires_classification_and_action(self) -> None:
        data = self.attempt().__dict__.copy()
        data["router"] = {"classification": "compiles"}
        with self.assertRaisesRegex(ValueError, "router.action"):
            Attempt(**data)


class CliTests(ScratchTest):
    def test_module_entry_point_validates_task(self) -> None:
        path = self.root / "task.json"
        path.write_text(json.dumps({
            "task_id": "t", "intended_theorem": "True", "initial_prompt": "prove",
            "retry_budget": 0, "response_budget": 1, "project_root": str(self.root),
        }), encoding="utf-8")
        output = StringIO()
        with redirect_stdout(output):
            code = main(["validate-task", str(path)])
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(output.getvalue())["task_id"], "t")

    def test_extract_command_reports_no_block(self) -> None:
        path = self.root / "response.txt"
        path.write_text("prose", encoding="utf-8")
        output = StringIO()
        with redirect_stdout(output):
            code = main(["extract-response", str(path)])
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(output.getvalue())["issues"][0]["kind"], "no_block")

    def test_cli_error_has_nonzero_exit(self) -> None:
        errors = StringIO()
        with redirect_stderr(errors):
            code = main(["validate-task", str(self.root / "missing.json")])
        self.assertEqual(code, 2)
        self.assertIn("error:", errors.getvalue())


if __name__ == "__main__":
    unittest.main()
