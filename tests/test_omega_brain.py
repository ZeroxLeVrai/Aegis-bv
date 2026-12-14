"""Tests omega_brain v2 : soundness différentielle, fail-closed, budgets,
déterminisme, mémoire, chaîne d'audit. Stdlib unittest uniquement.
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import tempfile
import unittest
from pathlib import Path

from aegis_bv import omega_brain as ob


class FakeClock:
    def __init__(self):
        self.t = 0.0

    def monotonic(self):
        return self.t

    def wall(self):
        return 1700000000.0 + self.t

    def advance(self, dt):
        self.t += dt


def _tools_all(name):
    return True


def _proof_file(directory):
    path = os.path.join(directory, "proof.lean")
    with open(path, "wb") as handle:
        handle.write(b"theorem demo : True := by trivial\n-- test artifact\n")
    return path


def _valid_verdict(source, candidate, width, proof_path, status="PROVED"):
    with open(proof_path, "rb") as handle:
        proof_sha = hashlib.sha256(handle.read()).hexdigest()
    return {
        "status": status,
        "source_sha256": ob.sha256_text(source),
        "candidate_sha256": ob.sha256_text(candidate),
        "width": width,
        "diff_check": {"lanes": 176, "passed": True},
        "bitwuzla": {"passed": True},
        "lean": {
            "passed": True, "kind": "bv_decide", "sorry_free": True,
            "axioms": sorted(ob.ALLOWED_AXIOMS),
            "proof_path": proof_path, "proof_sha256": proof_sha,
        },
    }


class RecordingJudge:
    def __init__(self, proof_path, status="PROVED", mutate=None, clock=None, delay=0.0):
        self.proof_path = proof_path
        self.status = status
        self.mutate = mutate
        self.clock = clock
        self.delay = delay
        self.calls = []

    def __call__(self, source, candidate, width):
        self.calls.append((source, candidate, width))
        if self.clock is not None and self.delay:
            self.clock.advance(self.delay)
        verdict = _valid_verdict(source, candidate, width, self.proof_path, self.status)
        if self.mutate is not None:
            self.mutate(verdict)
        return verdict


def _gen(prefix):
    counter = {"n": 0}

    def gen(source, width, limit, *args):
        out = []
        for _ in range(limit):
            counter["n"] += 1
            out.append("(%s %d %s)" % (prefix, counter["n"], source))
        return out

    return gen


def _brain(judge, generators, budget=None, memory_path=None, seed=0, clock=None,
           tool_probe=None, diagnose=None, slicer=None):
    adapters = ob.AdapterSet(judge=judge, generators=generators, diagnose=diagnose, slicer=slicer)
    return ob.OmegaBrain(
        adapters,
        budget=budget if budget is not None else ob.BrainBudget(max_rounds=4, max_candidates=16),
        memory_path=memory_path, seed=seed,
        clock=clock.monotonic if clock else None,
        wall_clock=clock.wall if clock else None,
        tool_probe=tool_probe if tool_probe else _tools_all)


class Base(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.proof = _proof_file(self._tmp.name)
        self.source = "(bvadd x #x00)"

    def assert_no_success_without_evidence(self, report):
        if report["status"] in ob.SUCCESS_STATUSES:
            self.assertTrue(any(t["evidence_valid"] for t in report["trials"]))
            self.assertIsNotNone(report["evidence"])
        else:
            self.assertNotIn(report["status"], ob.SUCCESS_STATUSES)


class TestInput(Base):
    def test_rejects_invalid_width(self):
        judge = RecordingJudge(self.proof)
        for bad in (7, 0, 256, 31, "32", None, True):
            with self.subTest(width=bad):
                report = _brain(judge, {"egraph": _gen("g")}).run(self.source, bad)
                self.assertEqual(report["outcome"], "input_rejected")
                self.assertEqual(judge.calls, [])

    def test_accepts_all_widths(self):
        for width in ob.ALLOWED_WIDTHS:
            with self.subTest(width=width):
                report = _brain(RecordingJudge(self.proof), {"egraph": _gen("g")}).run(self.source, width)
                self.assertEqual(report["outcome"], "verified")
                self.assertEqual(report["width"], width)
                self.assertEqual(report["lanes"], 176)

    def test_rejects_empty_oversized_control_nonstring(self):
        judge = RecordingJudge(self.proof)
        for bad in ("", "x" * (ob.MAX_IR_CHARS + 1), "x\x00y", 12345):
            with self.subTest(ir=type(bad)):
                report = _brain(judge, {"egraph": _gen("g")}).run(bad, 32)
                self.assertEqual(report["outcome"], "input_rejected")


class TestFailClosed(Base):
    def test_judge_unavailable(self):
        report = _brain(None, {"egraph": _gen("g")}).run(self.source, 32)
        self.assertEqual(report["status"], "UNAVAILABLE")

    def test_missing_tools_short_circuit(self):
        for absent in ("lean", "bitwuzla"):
            with self.subTest(tool=absent):
                judge = RecordingJudge(self.proof)
                report = _brain(judge, {"egraph": _gen("g")},
                                tool_probe=lambda n, a=absent: n != a).run(self.source, 32)
                self.assertEqual(report["reason"], "tool_missing")
                self.assertEqual(judge.calls, [])

    def test_no_generators(self):
        report = _brain(RecordingJudge(self.proof), {}).run(self.source, 32)
        self.assertEqual(report["reason"], "no_generator")

    def test_tool_probe_exception_is_absence(self):
        def broken(name):
            raise RuntimeError("probe")
        report = _brain(RecordingJudge(self.proof), {"egraph": _gen("g")},
                        tool_probe=broken).run(self.source, 32)
        self.assertEqual(report["reason"], "tool_missing")


class TestEvidenceGate(Base):
    def _run(self, mutate, status="PROVED"):
        judge = RecordingJudge(self.proof, status=status, mutate=mutate)
        return _brain(judge, {"egraph": _gen("g")},
                      budget=ob.BrainBudget(max_rounds=1, max_candidates=1)).run(self.source, 32)

    def test_valid_relays(self):
        for status in ("PROVED", "OK"):
            with self.subTest(status=status):
                report = self._run(None, status=status)
                self.assertEqual(report["status"], status)
                self.assertTrue(report["trials"][0]["evidence_valid"])

    def test_forbidden_axiom(self):
        report = self._run(lambda v: v["lean"].update(axioms=sorted(ob.ALLOWED_AXIOMS) + ["sorryAx"]))
        self.assertEqual(report["status"], "NOT_PROVED")
        self.assertEqual(report["trials"][0]["judge_status"], "PROVED")
        self.assertIn("evidence_rejected:axioms_forbidden", report["diagnostics"])

    def test_lanes_mismatch(self):
        report = self._run(lambda v: v["diff_check"].update(lanes=175))
        self.assertIn("evidence_rejected:lanes_mismatch", report["diagnostics"])

    def test_diff_failed(self):
        report = self._run(lambda v: v["diff_check"].update(passed=False))
        self.assertIn("evidence_rejected:diff_check_failed", report["diagnostics"])

    def test_bitwuzla_missing(self):
        report = self._run(lambda v: v.pop("bitwuzla"))
        self.assertIn("evidence_rejected:bitwuzla_missing_field", report["diagnostics"])

    def test_invalid_kind(self):
        report = self._run(lambda v: v["lean"].update(kind="native_decide"))
        self.assertIn("evidence_rejected:kind_invalid", report["diagnostics"])

    def test_sorry_flag(self):
        report = self._run(lambda v: v["lean"].update(sorry_free=False))
        self.assertIn("evidence_rejected:sorry_present", report["diagnostics"])

    def test_missing_artifact(self):
        report = self._run(lambda v: v["lean"].update(proof_path=os.path.join(self._tmp.name, "absent.lean")))
        self.assertIn("evidence_rejected:artifact_missing", report["diagnostics"])

    def test_missing_proof_hash(self):
        report = self._run(lambda v: v["lean"].pop("proof_sha256"))
        self.assertIn("evidence_rejected:proof_hash_missing", report["diagnostics"])
        self.assertEqual(report["status"], "NOT_PROVED")

    def test_hash_mismatch(self):
        report = self._run(lambda v: v["lean"].update(proof_sha256="0" * 64))
        self.assertIn("evidence_rejected:artifact_hash_mismatch", report["diagnostics"])

    def test_binding_mismatch(self):
        report = self._run(lambda v: v.update(candidate_sha256="f" * 64))
        self.assertIn("evidence_rejected:binding_candidate", report["diagnostics"])

    def test_width_binding_mismatch(self):
        report = self._run(lambda v: v.update(width=64))
        self.assertIn("evidence_rejected:binding_width", report["diagnostics"])

    def test_failed_never_upgraded(self):
        optimistic = lambda s, w: {"codes": ["looks_equivalent"], "hints": {"optimistic": True}}
        judge = RecordingJudge(self.proof, status="FAILED")
        report = _brain(judge, {"egraph": _gen("g")},
                        budget=ob.BrainBudget(max_rounds=2, max_candidates=4),
                        diagnose=optimistic).run(self.source, 32)
        self.assertEqual(report["reason"], "all_candidates_failed")
        for trial in report["trials"]:
            self.assertEqual(trial["judge_status"], "FAILED")
            self.assertFalse(trial["evidence_valid"])

    def test_non_dict_verdict(self):
        report = _brain(lambda s, c, w: "PROVED", {"egraph": _gen("g")},
                        budget=ob.BrainBudget(max_rounds=1, max_candidates=1)).run(self.source, 32)
        self.assertEqual(report["status"], "NOT_PROVED")
        self.assertIn("judge_invalid_verdict", report["diagnostics"])

    def test_success_vocabulary_property(self):
        mutations = [
            lambda v: v["lean"].update(axioms=["sorryAx"]),
            lambda v: v["diff_check"].update(lanes=1),
            lambda v: v["diff_check"].update(passed=False),
            lambda v: v["bitwuzla"].update(passed=False),
            lambda v: v["lean"].update(passed=False),
            lambda v: v["lean"].update(kind="sorry"),
            lambda v: v["lean"].update(sorry_free=False),
            lambda v: v["lean"].pop("proof_path"),
            lambda v: v["lean"].pop("proof_sha256"),
            lambda v: v.update(source_sha256="0" * 64),
            lambda v: v.update(width=8),
            lambda v: v.pop("diff_check"),
            lambda v: v.pop("lean"),
        ]
        for index, mutate in enumerate(mutations):
            with self.subTest(mutation=index):
                report = self._run(mutate)
                self.assert_no_success_without_evidence(report)
                self.assertNotIn(report["status"], ob.SUCCESS_STATUSES)


class TestBudgetsResilience(Base):
    def test_max_candidates(self):
        judge = RecordingJudge(self.proof, status="FAILED")
        report = _brain(judge, {"egraph": _gen("g")},
                        budget=ob.BrainBudget(max_rounds=64, max_candidates=5, max_candidates_per_round=4)).run(self.source, 32)
        self.assertEqual(report["candidates_judged"], 5)
        self.assertEqual(report["reason"], "budget_exhausted")

    def test_deadline(self):
        clock = FakeClock()
        judge = RecordingJudge(self.proof, status="FAILED", clock=clock, delay=10.0)
        report = _brain(judge, {"egraph": _gen("g")},
                        budget=ob.BrainBudget(max_rounds=64, max_candidates=100, max_wall_seconds=25.0),
                        clock=clock).run(self.source, 32)
        self.assertTrue(report["budget"]["deadline_hit"])
        self.assertEqual(report["candidates_judged"], 3)

    def test_hard_caps(self):
        report = _brain(RecordingJudge(self.proof, status="FAILED"), {"egraph": _gen("g")},
                        budget=ob.BrainBudget(10 ** 9, 10 ** 9, 10 ** 9, 1e12)).run(self.source, 32)
        self.assertLessEqual(report["budget"]["max_rounds"], ob.HARD_MAX_ROUNDS)
        self.assertLessEqual(report["budget"]["max_candidates"], ob.HARD_MAX_CANDIDATES)
        self.assertTrue(any(d.startswith("budget_clamped:") for d in report["diagnostics"]))

    def test_generator_exception_fail_soft(self):
        def broken(source, width, limit, *args):
            raise RuntimeError("gen")
        report = _brain(RecordingJudge(self.proof), {"broken": broken, "egraph": _gen("g")},
                        budget=ob.BrainBudget(max_rounds=4, max_candidates=8)).run(self.source, 32)
        self.assertEqual(report["outcome"], "verified")
        self.assertTrue(any(d.startswith("generator_exception:broken:") for d in report["diagnostics"]))

    def test_generator_disabled(self):
        def broken(source, width, limit, *args):
            raise RuntimeError("always")
        report = _brain(RecordingJudge(self.proof, status="FAILED"), {"broken": broken, "egraph": _gen("g")},
                        budget=ob.BrainBudget(max_rounds=10, max_candidates=40)).run(self.source, 32)
        self.assertIn("generator_disabled:broken", report["diagnostics"])
        self.assertEqual([t for t in report["trials"] if t["strategy"] == "broken"], [])

    def test_judge_exception_abort(self):
        def broken_judge(s, c, w):
            raise RuntimeError("judge")
        report = _brain(broken_judge, {"egraph": _gen("g")},
                        budget=ob.BrainBudget(max_rounds=8, max_candidates=32)).run(self.source, 32)
        self.assertEqual(report["reason"], "judge_failure")
        self.assertEqual(report["candidates_judged"], ob.JUDGE_ERROR_LIMIT)

    def test_diagnose_slicer_exceptions(self):
        def boom(s, w):
            raise RuntimeError("boom")
        report = _brain(RecordingJudge(self.proof), {"egraph": _gen("g")},
                        diagnose=boom, slicer=boom).run(self.source, 32)
        self.assertEqual(report["outcome"], "verified")
        self.assertTrue(any(d.startswith("diagnose_exception:") for d in report["diagnostics"]))
        self.assertTrue(any(d.startswith("slicer_exception:") for d in report["diagnostics"]))

    def test_identity_skipped(self):
        judge = RecordingJudge(self.proof)
        report = _brain(judge, {"egraph": lambda s, w, l, *a: [s]},
                        budget=ob.BrainBudget(max_rounds=2, max_candidates=4)).run(self.source, 32)
        self.assertEqual(judge.calls, [])
        self.assertIn("candidate_skipped:identity", report["diagnostics"])
        self.assertEqual(report["reason"], "no_judgeable_candidate")

    def test_duplicates_deduped(self):
        judge = RecordingJudge(self.proof, status="FAILED")
        report = _brain(judge, {"egraph": lambda s, w, l, *a: ["(same)"] * l},
                        budget=ob.BrainBudget(max_rounds=4, max_candidates=16)).run(self.source, 32)
        self.assertEqual(len(judge.calls), 1)
        self.assertGreater(report["budget"]["duplicates_skipped"], 0)

    def test_invalid_candidate_format(self):
        report = _brain(RecordingJudge(self.proof),
                        {"egraph": lambda s, w, l, *a: ["bad\x01ir", "(good)"]},
                        budget=ob.BrainBudget(max_rounds=1, max_candidates=4)).run(self.source, 32)
        self.assertIn("candidate_rejected:format", report["diagnostics"])
        self.assertEqual(report["outcome"], "verified")


class TestDeterminismMemoryAudit(Base):
    def test_determinism(self):
        reports = []
        for _ in range(2):
            clock = FakeClock()
            judge = RecordingJudge(self.proof, status="FAILED", clock=clock, delay=1.0)
            reports.append(_brain(judge, {"egraph": _gen("g"), "smt": _gen("s")},
                                  budget=ob.BrainBudget(max_rounds=3, max_candidates=6),
                                  seed=42, clock=clock).run(self.source, 32))
        self.assertEqual(reports[0], reports[1])

    def test_bandit_cold_start(self):
        report = _brain(RecordingJudge(self.proof, status="FAILED"),
                        {"beta": _gen("b"), "alpha": _gen("a")},
                        budget=ob.BrainBudget(max_rounds=1, max_candidates=1)).run(self.source, 32)
        self.assertEqual(report["trials"][0]["strategy"], "alpha")

    def test_bandit_exploits_history(self):
        memory_path = os.path.join(self._tmp.name, "memory.json")
        with open(memory_path, "w", encoding="utf-8") as handle:
            json.dump({"schema_version": 1,
                       "strategies": {"alpha": {"trials": 10, "successes": 9},
                                      "beta": {"trials": 10, "successes": 1}},
                       "failure_codes": {}}, handle)
        report = _brain(RecordingJudge(self.proof, status="FAILED"),
                        {"alpha": _gen("a"), "beta": _gen("b")},
                        budget=ob.BrainBudget(max_rounds=2, max_candidates=2),
                        memory_path=memory_path).run(self.source, 32)
        self.assertEqual(report["trials"][0]["strategy"], "alpha")
        self.assertTrue(report["memory"]["loaded"])

    def test_memory_roundtrip(self):
        memory_path = os.path.join(self._tmp.name, "nested", "memory.json")
        report = _brain(RecordingJudge(self.proof, status="FAILED"), {"egraph": _gen("g")},
                        budget=ob.BrainBudget(max_rounds=1, max_candidates=2),
                        memory_path=memory_path).run(self.source, 32)
        self.assertTrue(report["memory"]["saved"])
        stats, _, diags = ob.load_memory(memory_path)
        self.assertEqual(diags, [])
        self.assertEqual(stats["egraph"]["trials"], 2)

    def test_memory_corrupt_reset(self):
        memory_path = os.path.join(self._tmp.name, "memory.json")
        with open(memory_path, "w", encoding="utf-8") as handle:
            handle.write("{not json")
        report = _brain(RecordingJudge(self.proof), {"egraph": _gen("g")},
                        memory_path=memory_path).run(self.source, 32)
        self.assertEqual(report["outcome"], "verified")
        self.assertIn("memory_reset:corrupt", report["diagnostics"])

    def test_memory_oversized_reset(self):
        memory_path = os.path.join(self._tmp.name, "memory.json")
        with open(memory_path, "w", encoding="utf-8") as handle:
            handle.write("x" * (ob.MAX_MEMORY_BYTES + 1))
        report = _brain(RecordingJudge(self.proof), {"egraph": _gen("g")},
                        memory_path=memory_path).run(self.source, 32)
        self.assertIn("memory_reset:oversized", report["diagnostics"])

    def test_memory_schema_rejects_successes_gt_trials(self):
        memory_path = os.path.join(self._tmp.name, "memory.json")
        with open(memory_path, "w", encoding="utf-8") as handle:
            json.dump({"schema_version": 1,
                       "strategies": {"egraph": {"trials": 1, "successes": 5}},
                       "failure_codes": {}}, handle)
        stats, _, diags = ob.load_memory(memory_path)
        self.assertEqual(stats, {})
        self.assertIn("memory_reset:corrupt", diags)

    def test_audit_chain_integrity_and_verify(self):
        report = _brain(RecordingJudge(self.proof, status="FAILED"), {"egraph": _gen("g")},
                        budget=ob.BrainBudget(max_rounds=2, max_candidates=5)).run(self.source, 32)
        ok, reasons = ob.verify_audit_chain(report)
        self.assertTrue(ok)
        self.assertEqual(reasons, [])
        tampered = json.loads(json.dumps(report))
        tampered["trials"][0]["judge_status"] = "PROVED"
        ok, reasons = ob.verify_audit_chain(tampered)
        self.assertFalse(ok)
        self.assertIn("audit_chain_broken", reasons)

    def test_report_json_serializable(self):
        report = _brain(RecordingJudge(self.proof), {"egraph": _gen("g")}).run(self.source, 32)
        self.assertEqual(json.loads(json.dumps(report))["module"], "omega_brain")

    def test_hints_passed(self):
        captured = {}
        def gen(source, width, limit, rng, hints):
            captured.update(hints)
            return ["(candidate)"]
        diagnose = lambda s, w: {"codes": ["timeout"], "hints": {"prefer": "egraph"}}
        slicer = lambda s, w: ["(slice a)", "(slice b)"]
        report = _brain(RecordingJudge(self.proof), {"egraph": gen},
                        diagnose=diagnose, slicer=slicer).run(self.source, 32)
        self.assertEqual(report["outcome"], "verified")
        self.assertEqual(captured["codes"], ["timeout"])
        self.assertEqual(captured["slices"], ["(slice a)", "(slice b)"])


_BINOPS = {
    ast.BitAnd: lambda a, b: a & b, ast.BitOr: lambda a, b: a | b,
    ast.BitXor: lambda a, b: a ^ b, ast.Add: lambda a, b: a + b,
    ast.Sub: lambda a, b: a - b, ast.LShift: lambda a, b: a << b,
    ast.RShift: lambda a, b: a >> b,
}


def _eval(node, x, y, mask):
    if isinstance(node, ast.Expression):
        return _eval(node.body, x, y, mask)
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return node.value & mask
    if isinstance(node, ast.Name) and node.id in ("x", "y"):
        return x if node.id == "x" else y
    if isinstance(node, ast.BinOp) and type(node.op) in _BINOPS:
        left = _eval(node.left, x, y, mask)
        right = _eval(node.right, x, y, mask)
        if isinstance(node.op, (ast.LShift, ast.RShift)) and not 0 <= right < 8:
            raise ValueError("shift")
        return _BINOPS[type(node.op)](left, right) & mask
    raise ValueError("node")


class DifferentialJudge:
    """Juge honnête exhaustif width=8 (doublure de test uniquement)."""
    def __init__(self, proof_path):
        self.proof_path = proof_path
        self.calls = []

    def __call__(self, source, candidate, width):
        self.calls.append((source, candidate, width))
        if width != 8:
            return {"status": "UNKNOWN"}
        mask = 255
        try:
            src_ast = ast.parse(source, mode="eval")
            cand_ast = ast.parse(candidate, mode="eval")
            for x in range(256):
                for y in range(256):
                    if _eval(src_ast, x, y, mask) != _eval(cand_ast, x, y, mask):
                        return {"status": "FAILED"}
        except (SyntaxError, ValueError):
            return {"status": "FAILED"}
        return _valid_verdict(source, candidate, width, self.proof_path)


class TestDifferentialSoundness(Base):
    def test_equivalent_verified(self):
        judge = DifferentialJudge(self.proof)
        report = _brain(judge, {"egraph": lambda s, w, l, *a: ["x + 1", "x", "x & 0"]},
                        budget=ob.BrainBudget(max_rounds=1, max_candidates=3)).run("x + 0", 8)
        self.assertEqual(report["outcome"], "verified")
        self.assertEqual(report["best_candidate"], "x")
        self.assertEqual(report["trials"][0]["judge_status"], "FAILED")
        self.assertTrue(report["trials"][1]["evidence_valid"])

    def test_no_equivalent_never_verified(self):
        judge = DifferentialJudge(self.proof)
        report = _brain(judge, {"egraph": lambda s, w, l, *a: ["x", "x ^ 0", "x | 0"]},
                        budget=ob.BrainBudget(max_rounds=2, max_candidates=6)).run("x + 1", 8)
        self.assertEqual(report["status"], "NOT_PROVED")
        self.assertEqual(report["reason"], "all_candidates_failed")
        self.assert_no_success_without_evidence(report)

    def test_shift_sound(self):
        judge = DifferentialJudge(self.proof)
        report = _brain(judge, {"egraph": lambda s, w, l, *a: ["x << 1"]},
                        budget=ob.BrainBudget(max_rounds=1, max_candidates=1)).run("x + x", 8)
        self.assertEqual(report["outcome"], "verified")
        self.assertEqual(report["best_candidate"], "x << 1")


class TestLocalesSync(unittest.TestCase):
    def test_locales_synchronized(self):
        root = Path(__file__).resolve().parent.parent
        en_path = root / "aegis_bv" / "locales" / "en" / "strings.json"
        fr_path = root / "aegis_bv" / "locales" / "fr" / "strings.json"
        if not en_path.is_file() or not fr_path.is_file():
            raise unittest.SkipTest("locales absent in this checkout")
        en = json.loads(en_path.read_text(encoding="utf-8"))
        fr = json.loads(fr_path.read_text(encoding="utf-8"))
        self.assertEqual(set(en), set(fr))
        for key in en:
            if key.startswith("omega_brain."):
                self.assertTrue(fr[key])


if __name__ == "__main__":
    unittest.main()