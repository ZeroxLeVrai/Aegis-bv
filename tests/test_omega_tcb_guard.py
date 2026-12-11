"""Tests Omega TCB Guard : audit de preuve, intégrité IR anti-DoS, chaînes
d'audit, attestation TCB, registre SQLite WAL, noyau natif différentiel.

Aucun outil externe requis pour le cœur ; les validations natives et Lean
réelles sont gardées par @unittest.skipUnless (fail-soft du dépôt).
"""
import hashlib
import json
import os
import random
import shutil
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ir  # noqa: E402
import lean_judge  # noqa: E402
import tcb_guard as tg  # noqa: E402
from ir import parse_spec_ir, prog_to_lean  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None
HAVE_LEAN = shutil.which("lean") is not None


def _lean_src(name="tguard", width=64):
    return lean_judge.build_lean(name, "(x + x)", "(x <<< 1)", 1, width=width)


def _lean_out(name="tguard", axioms=("propext", "Classical.choice", "Quot.sound")):
    return f"'{name}' depends on axioms: [{', '.join(axioms)}]\n"


class GuardCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="aegis_tcb_")
        self.addCleanup(self.tmp.cleanup)
        self._old_cache = os.environ.get("AEGIS_CACHE")
        os.environ["AEGIS_CACHE"] = os.path.join(self.tmp.name, "cache.json")
        self._old_ledger = os.environ.get("AEGIS_TCB_LEDGER")
        os.environ["AEGIS_TCB_LEDGER"] = "0"

    def tearDown(self):
        for key, old in (("AEGIS_CACHE", self._old_cache),
                         ("AEGIS_TCB_LEDGER", self._old_ledger)):
            if old is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = old

    def write(self, text, name="proof.lean"):
        path = os.path.join(self.tmp.name, name)
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(text)
        return path


class TestProofAudit(GuardCase):
    def test_healthy_proof_accepted(self):
        src = _lean_src()
        path = self.write(src)
        verdict = tg.audit_lean_proof(path, _lean_out(), theorem="tguard",
                                      lean_code=src, width=64)
        self.assertTrue(verdict["ok"], verdict["codes"])
        self.assertEqual(verdict["status"], "OK")
        self.assertEqual(verdict["sha256"], tg.sha256_text(src))
        self.assertIn("bv_decide", verdict["tactics"])

    def test_header_comments_do_not_trigger_false_rejection(self):
        """Régression : LEAN_HEADER contient « zéro Mathlib, zéro sorry »."""
        self.assertIn("sorry", lean_judge.LEAN_HEADER)
        self.assertIn("Mathlib", lean_judge.LEAN_HEADER)
        src = _lean_src()
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src)
        self.assertTrue(verdict["ok"], verdict["codes"])

    def test_sorry_axiom_in_output_rejected(self):
        src = _lean_src()
        out = _lean_out(axioms=("propext", "sorryAx"))
        verdict = tg.audit_lean_proof(self.write(src), out, theorem="tguard",
                                      lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("forbidden_output:sorry_axiom", verdict["codes"])

    def test_foreign_axiom_rejected(self):
        src = _lean_src()
        out = _lean_out(axioms=("propext", "someForeignAx"))
        verdict = tg.audit_lean_proof(self.write(src), out, theorem="tguard",
                                      lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("axioms_forbidden", verdict["codes"])

    def test_full_whitelist_accepted(self):
        src = _lean_src()
        out = _lean_out(axioms=tuple(sorted(tg.ALLOWED_AXIOMS)))
        verdict = tg.audit_lean_proof(self.write(src), out, theorem="tguard",
                                      lean_code=src)
        self.assertTrue(verdict["ok"], verdict["codes"])

    def test_no_axiom_dependency_accepted(self):
        src = _lean_src()
        out = "'tguard' does not depend on any axioms\n"
        verdict = tg.audit_lean_proof(self.write(src), out, theorem="tguard",
                                      lean_code=src)
        self.assertTrue(verdict["ok"], verdict["codes"])
        self.assertEqual(verdict["axioms"], [])

    def test_artifact_modified_on_disk_rejected(self):
        src = _lean_src()
        path = self.write(src)
        with open(path, "a", encoding="utf-8") as handle:
            handle.write("\n-- tampered after execution\n")
        verdict = tg.audit_lean_proof(path, _lean_out(), theorem="tguard",
                                      lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("artifact_content_mismatch", verdict["codes"])

    def test_expected_hash_mismatch_rejected(self):
        src = _lean_src()
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src,
                                      expected_sha256="0" * 64)
        self.assertFalse(verdict["ok"])
        self.assertIn("expected_hash_mismatch", verdict["codes"])

    def test_expected_hash_match_accepted(self):
        src = _lean_src()
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src,
                                      expected_sha256=tg.sha256_text(src))
        self.assertTrue(verdict["ok"], verdict["codes"])

    def test_sorry_in_source_rejected(self):
        src = _lean_src().replace("bv_decide", "sorry")
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("forbidden_source:sorry", verdict["codes"])

    def test_native_decide_rejected(self):
        src = _lean_src().replace("bv_decide", "native_decide")
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("forbidden_source:native_decide", verdict["codes"])

    def test_skip_kernel_tc_rejected(self):
        src = "set_option debug.skipKernelTC true\n" + _lean_src()
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("forbidden_source:skip_kernel_tc", verdict["codes"])

    def test_axiom_declaration_rejected(self):
        src = _lean_src() + "\naxiom evil : False\n"
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("forbidden_source:axiom_decl", verdict["codes"])

    def test_mathlib_import_rejected(self):
        src = "import Mathlib.Tactic\n" + _lean_src()
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("forbidden_source:mathlib", verdict["codes"])

    def test_missing_axiom_command_rejected(self):
        src = _lean_src().replace("#print axioms tguard", "")
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("axiom_command_missing", verdict["codes"])

    def test_missing_report_rejected(self):
        src = _lean_src()
        verdict = tg.audit_lean_proof(self.write(src), "nothing here\n",
                                      theorem="tguard", lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("axiom_report_missing", verdict["codes"])

    def test_duplicated_report_rejected(self):
        src = _lean_src()
        verdict = tg.audit_lean_proof(self.write(src), _lean_out() * 2,
                                      theorem="tguard", lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("axiom_report_duplicated", verdict["codes"])

    def test_missing_tactic_rejected(self):
        src = _lean_src().replace("<;> bv_decide", "<;> trivial")
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("proof_tactic_missing", verdict["codes"])

    def test_omega_tactic_accepted(self):
        src = (_lean_src().replace("<;> bv_decide", "<;> omega"))
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src)
        self.assertTrue(verdict["ok"], verdict["codes"])

    def test_lean_error_in_output_rejected(self):
        src = _lean_src()
        out = "error: unknown identifier\n" + _lean_out()
        verdict = tg.audit_lean_proof(self.write(src), out, theorem="tguard",
                                      lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("lean_error_in_output", verdict["codes"])

    def test_missing_artifact_is_never_ok(self):
        verdict = tg.audit_lean_proof(os.path.join(self.tmp.name, "absent.lean"),
                                      _lean_out(), theorem="tguard")
        self.assertFalse(verdict["ok"])
        self.assertEqual(verdict["status"], "MISSING")
        self.assertNotIn(verdict["status"], tg.SUCCESS_STATUSES)

    def test_empty_artifact_rejected(self):
        path = self.write("", "empty.lean")
        verdict = tg.audit_lean_proof(path, _lean_out(), theorem="tguard")
        self.assertFalse(verdict["ok"])
        self.assertIn("artifact_empty", verdict["codes"])

    def test_missing_output_rejected(self):
        src = _lean_src()
        verdict = tg.audit_lean_proof(self.write(src), None, theorem="tguard",
                                      lean_code=src)
        self.assertFalse(verdict["ok"])
        self.assertIn("lean_output_missing", verdict["codes"])

    def test_status_vocabulary_never_proved(self):
        src = _lean_src()
        for out in (_lean_out(), "", "error: x\n"):
            verdict = tg.audit_lean_proof(self.write(src), out, theorem="tguard")
            self.assertNotIn(verdict["status"], tg.SUCCESS_STATUSES)

    def test_comment_stripper_nested_blocks(self):
        code = "a /- outer /- inner -/ still -/ b -- sorry\ntheorem t := by bv_decide"
        stripped = tg.strip_lean_comments(code)
        self.assertNotIn("sorry", stripped)
        self.assertIn("bv_decide", stripped)
        self.assertEqual(len(stripped), len(code))

    def test_all_proof_widths_audited(self):
        for width in (8, 16, 32, 64, 128):
            with self.subTest(width=width):
                src = _lean_src(width=width)
                verdict = tg.audit_lean_proof(self.write(src, f"w{width}.lean"),
                                              _lean_out(), theorem="tguard",
                                              lean_code=src, width=width)
                self.assertTrue(verdict["ok"], verdict["codes"])


class TestIrValidation(GuardCase):
    def test_valid_program_all_widths(self):
        for width in ir.WIDTHS:
            with self.subTest(width=width):
                verdict = tg.validate_ir(parse_spec_ir("add:0,0"), [0, 1], 1, width)
                self.assertTrue(verdict["ok"], verdict["codes"])
                self.assertEqual(verdict["cost"], 1)
                self.assertEqual(len(verdict["sha256"]), 64)

    def test_shift_and_mul_chain_valid(self):
        prog = [("shl", 0, 3, 0, 3), ("add", 4, 0, 0, 0)]
        verdict = tg.validate_ir(prog, [0, 1, 3], 1, 64)
        self.assertTrue(verdict["ok"], verdict["codes"])
        self.assertEqual(verdict["cost"], 2)
        self.assertEqual(verdict["depth"], 2)

    def test_malformed_tuple_rejected(self):
        for bad, code in (([("add", 0, 1, 0)], "inst_arity"),
                          ([("nope", 0, 1, 0, 0)], "op_unknown"),
                          ([("add", "0", 1, 0, 0)], "reg_type"),
                          ([("add", True, 1, 0, 0)], "reg_type"),
                          ([("add", -1, 1, 0, 0)], "reg_negative"),
                          ([("add", 0, 3, 0, 0)], "reg_forward"),
                          ([("add", 0, 1, 0, "0")], "imm_type"),
                          ([("add", 0, 1, 0, -1)], "imm_range"),
                          (["add"], "inst_type")):
            with self.subTest(code=code):
                verdict = tg.validate_ir(bad, [0, 1], 1, 64)
                self.assertFalse(verdict["ok"])
                self.assertIn(code, verdict["codes"])

    def test_bad_constants_rejected(self):
        for consts, code in (([1 << 64], "const_out_of_mask"),
                             ([-1], "const_out_of_mask"),
                             ([True], "const_type"),
                             (["0"], "const_type"),
                             ("0,1", "const_type")):
            with self.subTest(code=code, consts=str(consts)[:20]):
                verdict = tg.validate_ir(parse_spec_ir("add:0,0"), consts, 1, 64)
                self.assertFalse(verdict["ok"])
                self.assertIn(code, verdict["codes"])

    def test_width_and_arity_rejected(self):
        for width in (7, 0, 63, 255, 1024, "64", None, True):
            with self.subTest(width=width):
                self.assertIn("width_invalid",
                              tg.validate_ir(parse_spec_ir("add:0,0"), [0, 1], 1, width)["codes"])
        for n in (0, -1, 99, "1", True):
            with self.subTest(n=n):
                self.assertIn("n_inputs_range",
                              tg.validate_ir(parse_spec_ir("add:0,0"), [0, 1], n, 64)["codes"])

    def test_shift_requires_constant_register(self):
        verdict = tg.validate_ir([("shl", 0, 0, 0, 1)], [0, 1], 1, 64)
        self.assertFalse(verdict["ok"])
        self.assertIn("shift_const_reg", verdict["codes"])

    def test_simd_width_mismatch_rejected(self):
        verdict = tg.validate_ir([("vadd32", 0, 1, 0, 0)], [0, 1], 2, 64)
        self.assertFalse(verdict["ok"])
        self.assertIn("simd_width_invalid", verdict["codes"])

    def test_simd_valid_at_128(self):
        verdict = tg.validate_ir([("vadd32", 0, 1, 0, 0)], [0, 1], 2, 128)
        self.assertTrue(verdict["ok"], verdict["codes"])

    def test_lut3_imm_bound(self):
        self.assertIn("lut3_imm_range",
                      tg.validate_ir([("lut3", 0, 1, 2, 300)], [0, 1], 3, 128)["codes"])
        self.assertTrue(tg.validate_ir([("lut3", 0, 1, 2, 0xCA)], [0, 1], 3, 128)["ok"])

    def test_explosion_bounds(self):
        big = [("add", 0, 0, 0, 0)] * (tg.MAX_IR_INSTRUCTIONS + 1)
        self.assertIn("prog_too_large", tg.validate_ir(big, [0, 1], 1, 64)["codes"])
        self.assertIn("consts_too_large",
                      tg.validate_ir(parse_spec_ir("add:0,0"),
                                     [0] * (tg.MAX_IR_CONSTANTS + 1), 1, 64)["codes"])
        self.assertIn("registers_too_large",
                      tg.validate_ir([("add", 0, 0, 0, 0)] * 100,
                                     [0] * tg.MAX_REGISTERS, 1, 64)["codes"])
        self.assertIn("prog_empty", tg.validate_ir([], [0, 1], 1, 64)["codes"])

    def test_deep_ssa_chain_rejected(self):
        n_base = 3
        prog = [("add", 0, 2, 0, 0)]
        for i in range(tg.MAX_SSA_DEPTH + 8):
            prog.append(("add", n_base + len(prog) - 1, 2, 0, 0))
        verdict = tg.validate_ir(prog, [0, 1], 1, 64)
        self.assertFalse(verdict["ok"])
        self.assertIn("depth_too_large", verdict["codes"])

    def test_self_reference_is_not_forward(self):
        verdict = tg.validate_ir([("xor", 0, 0, 0, 0)], [0, 1], 1, 64)
        self.assertTrue(verdict["ok"], verdict["codes"])

    def test_ir_text_roundtrip_lossless(self):
        prog = [("lut3", 0, 1, 2, 0x96), ("shl", 3, 2, 0, 3)]
        self.assertEqual(tg.text_to_ir(tg.ir_to_text(prog)), prog)
        with self.assertRaises(ValueError):
            tg.text_to_ir("add:0,1")

    def test_semantic_hash_stable_and_width_scoped(self):
        prog = parse_spec_ir("add:0,0")
        a = tg.semantic_hash(prog, [0, 1], 1, 64)
        self.assertEqual(a, tg.semantic_hash(prog, [0, 1], 1, 64))
        self.assertNotEqual(a, tg.semantic_hash(prog, [0, 1], 1, 32))


class TestBulkAndNative(GuardCase):
    def items(self, n=24):
        rng = random.Random(7)
        out = []
        for k in range(n):
            width = (8, 16, 32, 64, 128)[k % 5]
            consts = [0, 1, rng.randrange(1, 1 << 8)]
            out.append(([("shl", 0, 3, 0, 3), ("add", 4, 0, 0, 0)], consts, 1, width))
        return out

    def test_bulk_python_matches_reference(self):
        items = self.items()
        rows = tg.semantic_hashes_bulk(items, threads=4, use_native=False)
        self.assertEqual(len(rows), len(items))
        for row, item in zip(rows, items):
            ref = tg.validate_ir(*item)
            self.assertEqual(row["sha256"], ref["sha256"])
            self.assertEqual(row["cost"], ref["cost"])
            self.assertEqual(row["depth"], ref["depth"])
            self.assertEqual(row["engine"], "python")

    def test_bulk_deterministic_ordering(self):
        items = self.items()
        a = tg.aggregate_by_sha(tg.semantic_hashes_bulk(items, threads=3))
        b = tg.aggregate_by_sha(tg.semantic_hashes_bulk(items, threads=5))
        self.assertEqual(a, b)

    def test_bulk_empty(self):
        self.assertEqual(tg.semantic_hashes_bulk([]), [])

    def test_native_disabled_is_fail_soft(self):
        with mock.patch.object(tg, "_compile_native", return_value=None):
            rows = tg.semantic_hashes_bulk(self.items(6), threads=2)
        self.assertTrue(all(r["engine"] == "python" for r in rows))

    def test_native_disagreement_disables_and_falls_back(self):
        items = self.items(6)
        fake = ["R\t1\t-\t1\t1\t" + "f" * 64 for _ in items]
        with mock.patch.object(tg, "_compile_native", return_value="/fake/bin"), \
                mock.patch.object(tg, "_native_batch", return_value=fake), \
                mock.patch.object(tg, "disable_native") as disable:
            rows = tg.semantic_hashes_bulk(items, threads=2)
        disable.assert_called()
        self.assertTrue(all(r["engine"] == "python" for r in rows))
        for row, item in zip(rows, items):
            self.assertEqual(row["sha256"], tg.validate_ir(*item)["sha256"])

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_native_compiles_and_matches_python(self):
        self.assertTrue(tg.native_available())
        items = self.items(30)
        rows = tg.semantic_hashes_bulk(items, threads=4)
        for row, item in zip(rows, items):
            ref = tg.validate_ir(*item)
            self.assertEqual(row["sha256"], ref["sha256"])
            self.assertEqual(row["ok"], ref["ok"])
            self.assertEqual(row["codes"], ref["codes"])
            self.assertEqual(row["cost"], ref["cost"])
            self.assertEqual(row["depth"], ref["depth"])

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_native_self_test(self):
        result = tg.self_test()
        self.assertTrue(result["ok"], result)

    @unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
    def test_native_rejects_same_cases_as_python(self):
        bad = [([("add", 0, 9, 0, 0)], [0, 1], 1, 64),
               ([("shl", 0, 0, 0, 1)], [0, 1], 1, 64),
               ([("vadd32", 0, 1, 0, 0)], [0, 1], 2, 64),
               ([("add", 0, 1, 0, 0)], [1 << 64], 1, 64)]
        rows = tg.semantic_hashes_bulk(bad, threads=2)
        for row, item in zip(rows, bad):
            ref = tg.validate_ir(*item)
            self.assertEqual(row["ok"], ref["ok"])
            self.assertEqual(row["codes"], ref["codes"])


class TestAuditChain(GuardCase):
    def build_report(self, trials=3, status="NOT_PROVED", evidence_valid=False):
        head = "0" * 64
        rows = []
        for k in range(trials):
            entry = {"index": k + 1, "round": k, "strategy": "egraph",
                     "candidate_sha256": tg.sha256_text(f"c{k}"),
                     "judge_status": "FAILED", "evidence_valid": evidence_valid,
                     "evidence_rejections": [], "duration_s": 0.01}
            digest = hashlib.sha256((head + tg.canonical_json(entry)).encode()).hexdigest()
            entry["entry_hash"] = digest
            head = digest
            rows.append(entry)
        return {"schema_version": 1, "module": "omega_brain", "outcome": "not_proved",
                "status": status, "trials": rows, "audit_head": head,
                "best_candidate": None, "evidence": None}

    def test_valid_chain_verified(self):
        report = self.build_report()
        ok, codes = tg.verify_audit_chain(report)
        self.assertTrue(ok)
        self.assertEqual(codes, [])
        self.assertTrue(tg.verify_report(report)["ok"])

    def test_tampered_trial_rejected(self):
        report = self.build_report()
        report["trials"][1]["judge_status"] = "PROVED"
        ok, codes = tg.verify_audit_chain(report)
        self.assertFalse(ok)
        self.assertIn("audit_chain_broken", codes)

    def test_tampered_head_rejected(self):
        report = self.build_report()
        report["audit_head"] = "f" * 64
        ok, codes = tg.verify_audit_chain(report)
        self.assertFalse(ok)
        self.assertIn("audit_head_mismatch", codes)

    def test_empty_report_chain(self):
        ok, codes = tg.verify_audit_chain({"trials": [], "audit_head": "0" * 64})
        self.assertTrue(ok, codes)

    def test_success_without_evidence_rejected(self):
        report = self.build_report(status="PROVED")
        verdict = tg.verify_report(report)
        self.assertFalse(verdict["ok"])
        self.assertIn("evidence_missing", verdict["codes"])
        self.assertFalse(verdict["verified"])

    def test_success_with_full_evidence_verified(self):
        src = _lean_src()
        path = self.write(src)
        report = self.build_report(trials=1, status="PROVED", evidence_valid=True)
        report["best_candidate"] = "cand"
        report["evidence"] = {
            "status": "PROVED", "width": 64, "lanes": 176,
            "source_sha256": tg.sha256_text("src"),
            "candidate_sha256": tg.sha256_text("cand"),
            "diff_check": {"lanes": 176, "passed": True},
            "bitwuzla": {"passed": True},
            "lean": {"passed": True, "kind": "bv_decide", "sorry_free": True,
                     "axioms": sorted(tg.ALLOWED_AXIOMS), "proof_path": path,
                     "proof_sha256": tg.sha256_text(src)},
        }
        verdict = tg.verify_report(report, source="src")
        self.assertTrue(verdict["ok"], verdict["codes"])
        self.assertTrue(verdict["verified"])

    def test_evidence_mutations_all_rejected(self):
        src = _lean_src()
        path = self.write(src)
        base = {
            "status": "PROVED", "width": 64, "lanes": 176,
            "source_sha256": tg.sha256_text("src"),
            "candidate_sha256": tg.sha256_text("cand"),
            "diff_check": {"lanes": 176, "passed": True},
            "bitwuzla": {"passed": True},
            "lean": {"passed": True, "kind": "bv_decide", "sorry_free": True,
                     "axioms": sorted(tg.ALLOWED_AXIOMS), "proof_path": path,
                     "proof_sha256": tg.sha256_text(src)},
        }
        mutations = [
            lambda e: e.update(lanes=175),
            lambda e: e["diff_check"].update(passed=False),
            lambda e: e["bitwuzla"].update(passed=False),
            lambda e: e["lean"].update(passed=False),
            lambda e: e["lean"].update(kind="native_decide"),
            lambda e: e["lean"].update(sorry_free=False),
            lambda e: e["lean"].update(axioms=["sorryAx"]),
            lambda e: e["lean"].update(proof_sha256="0" * 64),
            lambda e: e["lean"].pop("proof_sha256"),
            lambda e: e.update(candidate_sha256="f" * 64),
            lambda e: e.pop("lean"),
        ]
        for index, mutate in enumerate(mutations):
            with self.subTest(mutation=index):
                report = self.build_report(trials=1, status="PROVED",
                                           evidence_valid=True)
                report["best_candidate"] = "cand"
                evidence = json.loads(json.dumps(base))
                mutate(evidence)
                report["evidence"] = evidence
                verdict = tg.verify_report(report, source="src")
                self.assertFalse(verdict["ok"])
                self.assertFalse(verdict["verified"])


class TestTcbAttestation(GuardCase):
    def test_critical_modules_hashed(self):
        manifest = tg.attest_tcb()
        self.assertTrue(manifest["ok"], manifest["codes"])
        for name in ("ir.py", "lean_judge.py", "tcb_guard.py"):
            self.assertIn(name, manifest["files"])
            self.assertEqual(len(manifest["files"][name]["sha256"]), 64)
        self.assertEqual(len(manifest["manifest_sha256"]), 64)

    def test_manifest_deterministic(self):
        a = tg.attest_tcb()["manifest_sha256"]
        b = tg.attest_tcb()["manifest_sha256"]
        self.assertEqual(a, b)

    def test_axiom_allowlist_divergence_detected(self):
        widened = set(lean_judge.AXIOMS_ALLOWED) | {"evilAx"}
        with mock.patch.object(lean_judge, "AXIOMS_ALLOWED", widened):
            manifest = tg.attest_tcb()
        self.assertFalse(manifest["ok"])
        self.assertIn("axiom_allowlist_divergence", manifest["codes"])

    def test_missing_module_detected(self):
        manifest = tg.attest_tcb(modules=("ir.py", "does_not_exist.py"))
        self.assertFalse(manifest["ok"])
        self.assertTrue(any(c.startswith("tcb_module_missing:") for c in manifest["codes"]))

    def test_policy_matches_judge(self):
        self.assertEqual(frozenset(lean_judge.AXIOMS_ALLOWED), tg.ALLOWED_AXIOMS)
        self.assertEqual(tuple(ir.WIDTHS), tg.GUARD_WIDTHS)

    def test_tool_versions_fail_soft(self):
        with mock.patch.object(tg.shutil, "which", return_value=None):
            tg._tool_cache.clear()
            versions = tg.tool_versions(("lean", "rustc"))
        self.assertEqual(versions, {"lean": None, "rustc": None})
        tg._tool_cache.clear()


class TestSqliteLedger(GuardCase):
    def db_path(self):
        return os.path.join(self.tmp.name, "ledger", "tcb.sqlite3")

    def test_wal_mode_and_roundtrip(self):
        store = tg.TcbStore(self.db_path())
        self.addCleanup(store.close)
        self.assertTrue(store.available, store.codes)
        self.assertEqual(store.journal_mode(), "wal")
        src = _lean_src()
        verdict = tg.audit_lean_proof(self.write(src), _lean_out(),
                                      theorem="tguard", lean_code=src, store=store)
        self.assertTrue(verdict["ok"])
        history = store.history_proof(verdict["sha256"])
        self.assertEqual(len(history), 1)
        self.assertTrue(history[0]["ok"])
        self.assertEqual(store.counts()["proof_audit"], 1)

    def test_ir_report_manifest_recorded(self):
        store = tg.TcbStore(self.db_path())
        self.addCleanup(store.close)
        store.record_ir(tg.validate_ir(parse_spec_ir("add:0,0"), [0, 1], 1, 64))
        store.record_report({"ok": True, "codes": [], "audit_head": "0" * 64})
        store.record_manifest(tg.attest_tcb())
        counts = store.counts()
        self.assertEqual(counts["ir_audit"], 1)
        self.assertEqual(counts["report_audit"], 1)
        self.assertEqual(counts["tcb_manifest"], 1)

    def test_ledger_is_not_an_authority(self):
        """Un OK enregistré ne doit jamais être relu comme verdict."""
        store = tg.TcbStore(self.db_path())
        self.addCleanup(store.close)
        src = _lean_src()
        path = self.write(src)
        tg.audit_lean_proof(path, _lean_out(), theorem="tguard",
                            lean_code=src, store=store)
        with open(path, "a", encoding="utf-8") as handle:
            handle.write("\n-- tampered\n")
        again = tg.audit_lean_proof(path, _lean_out(), theorem="tguard",
                                    lean_code=src, store=store)
        self.assertFalse(again["ok"])
        self.assertEqual(len(store.history_proof(tg.sha256_text(src))), 2)

    def test_corrupt_db_fail_soft(self):
        path = self.db_path()
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as handle:
            handle.write(b"this is not a sqlite database at all" * 64)
        store = tg.TcbStore(path)
        self.addCleanup(store.close)
        self.assertFalse(store.available)
        self.assertIn("store_open_failed", store.codes)
        self.assertFalse(store.record_ir({"ok": True, "codes": []}))
        self.assertEqual(store.history_proof("x"), [])
        self.assertFalse(store.prune())

    def test_prune_bounds_ledger(self):
        store = tg.TcbStore(self.db_path())
        self.addCleanup(store.close)
        for _ in range(12):
            store.record_ir(tg.validate_ir(parse_spec_ir("add:0,0"), [0, 1], 1, 64))
        self.assertTrue(store.prune(max_rows=5))
        self.assertEqual(store.counts()["ir_audit"], 5)

    def test_default_path_respects_aegis_cache(self):
        self.assertTrue(tg.default_db_path().startswith(self.tmp.name))


class TestStageFailSoft(GuardCase):
    """Fail-soft des étages GÉNÉRATEURS (review « marche parfois ») : un
    crash moteur Rust, Bitwuzla ou demanded-bits ne doit JAMAIS propager
    d'exception — statut honnête à la place. Les étages juges (diff_check,
    Lean, audits TCB) restent stricts : écarter un candidat ne peut que
    BAISSER un statut, jamais produire un PROVED non mérité."""

    def setUp(self):
        super().setUp()
        import pipeline
        self.pipeline = pipeline

    def test_engine_crash_is_fail_soft(self):
        import contextlib
        import io
        import engine
        spec = parse_spec_ir("add:0,1")
        out = io.StringIO()
        with mock.patch.object(engine, "compile_engine", return_value=None), \
                mock.patch.object(engine, "run_engine",
                                  side_effect=RuntimeError("boom moteur")), \
                contextlib.redirect_stdout(out), \
                mock.patch("sys.stderr", new=io.StringIO()):
            res = self.pipeline.optimize(spec, [0, 1], 1, name="tsofteng",
                                         max_cost=3, width=64, race=False,
                                         use_cache=False, verbose=True)
        self.assertEqual(res["status"], "FAILED")
        self.assertIn("CRASH:RuntimeError", out.getvalue())

    def test_smt_crash_is_fail_soft(self):
        import io
        spec = parse_spec_ir("add:0,1")
        with mock.patch.object(self.pipeline, "synthesize_with_consts",
                               side_effect=ValueError("bitwuzla boom")), \
                mock.patch("sys.stderr", new=io.StringIO()):
            res = self.pipeline.optimize(spec, [0, 1], 1, name="tsoftsmt",
                                         max_cost=3, width=64, race=False,
                                         use_cache=False, verbose=False)
        self.assertEqual(res["status"], "FAILED")

    def test_oracle_crash_rejects_candidate_without_crashing(self):
        import contextlib
        import io
        import lean_judge
        out = io.StringIO()
        spec = parse_spec_ir("mul:0,4")
        with mock.patch.object(lean_judge, "run_lean",
                               side_effect=AssertionError("ne doit pas "
                                                          "être appelé")), \
                mock.patch.object(self.pipeline, "symbolic_equiv_ir_status",
                                  side_effect=RuntimeError("bitwuzla crash")), \
                contextlib.redirect_stdout(out), \
                mock.patch("sys.stderr", new=io.StringIO()) as err:
            res = self.pipeline.optimize(spec, [0, 1, 2, 5, 7, 9], 1,
                                         name="tsoftoracle", max_cost=12,
                                         width=64, fast=True, use_cache=False,
                                         verbose=True)
        self.assertEqual(res["status"], "FAILED")
        self.assertIn("oracle 1+2 : exception (RuntimeError)", out.getvalue())
        self.assertIn("verdict=REJECTED", err.getvalue())

    def test_demanded_bits_crash_falls_back_to_full_mask(self):
        import io
        import lean_judge
        spec = parse_spec_ir("mul:0,4")

        def fake_lean(code, path, arity=1, keep=False, timeout=300):
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(code)
            return ("OK", "'tsoftdem' depends on axioms: "
                          "[propext, Classical.choice, Quot.sound]\n", 0.01)

        with mock.patch.object(self.pipeline, "prog_demanded_bits",
                               side_effect=RuntimeError("dem boom")), \
                mock.patch.object(lean_judge, "run_lean",
                                  side_effect=fake_lean), \
                mock.patch.object(self.pipeline, "symbolic_equiv_ir_status",
                                  return_value=("UNSAT", None)), \
                mock.patch("sys.stderr", new=io.StringIO()):
            res = self.pipeline.optimize(spec, [0, 1, 2, 5, 7, 9], 1,
                                         name="tsoftdem", max_cost=12,
                                         width=64, demanded="auto", fast=True,
                                         use_cache=False, verbose=False)
        self.assertEqual(res["status"], "PROVED")


class TestStrictTcbRefusal(GuardCase):
    """--strict-tcb doit pouvoir REFUSER un PROVED (review 0.2.0, bloquant 3)
    : un fast-path (recherche Rust/SMT tronquée) et un PROVED sans audit TCB
    sont refusés avec un motif explicite ; sans le mode strict, aucun refus."""

    def setUp(self):
        super().setUp()
        import pipeline
        self.pipeline = pipeline
        self._old = os.environ.get("AEGIS_STRICT_TCB")
        os.environ["AEGIS_STRICT_TCB"] = "1"
        self.addCleanup(self._restore)

    def _restore(self):
        if self._old is None:
            os.environ.pop("AEGIS_STRICT_TCB", None)
        else:
            os.environ["AEGIS_STRICT_TCB"] = self._old

    def test_fast_path_proved_is_refused(self):
        st = {"fast_skipped": True, "tcb_audits": 3}
        self.assertEqual(self.pipeline._tcb_strict_refusal(st, 3),
                         "strict_fast_path_refused")

    def test_zero_audit_proved_is_refused(self):
        st = {"fast_skipped": False}
        self.assertEqual(self.pipeline._tcb_strict_refusal(st, 0),
                         "strict_no_tcb_audit")

    def test_full_chain_proved_is_accepted(self):
        st = {"fast_skipped": False, "tcb_audits": 2}
        self.assertIsNone(self.pipeline._tcb_strict_refusal(st, 2))

    def test_no_strict_env_no_refusal(self):
        os.environ.pop("AEGIS_STRICT_TCB", None)
        self.assertIsNone(
            self.pipeline._tcb_strict_refusal({"fast_skipped": True}, 0))

    def _fake_lean(self, code, path, arity=1, keep=False, timeout=300):
        import lean_judge
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(code)
        th = [l for l in code.splitlines() if l.startswith("theorem")]
        name = th[-1].split()[1].rstrip("(") if th else "unknown"
        return ("OK", f"'{name}' depends on axioms: "
                      "[propext, Classical.choice, Quot.sound]\n", 0.05)

    def _warm_cache(self, name="tcachewarm"):
        """Premier run (fast, Lean+Bitwuzla simulés) : PROVED + cache écrit.
        Le strict est neutralisé pendant la CHAUFFE (le setUp de la classe
        le pose) — seul le run testé doit subir la garde."""
        import io
        import lean_judge
        spec = parse_spec_ir("mul:0,4")
        strict_saved = os.environ.pop("AEGIS_STRICT_TCB", None)
        try:
            with mock.patch.object(lean_judge, "run_lean",
                                   side_effect=self._fake_lean), \
                    mock.patch.object(self.pipeline, "_tcb_orig_run_lean",
                                      side_effect=self._fake_lean), \
                    mock.patch.object(self.pipeline, "symbolic_equiv_ir_status",
                                      return_value=("UNSAT", None)), \
                    mock.patch("sys.stderr", new=io.StringIO()):
                first = self.pipeline.optimize(spec, [0, 1, 2, 5, 7, 9], 1,
                                               name=name, max_cost=12,
                                               width=64, fast=True,
                                               use_cache=True, verbose=False)
        finally:
            if strict_saved is not None:
                os.environ["AEGIS_STRICT_TCB"] = strict_saved
        self.assertEqual(first["status"], "PROVED")
        return spec

    def test_cache_hit_with_fast_strict_is_refused(self):
        """T1 (review cache×strict) : cache chaud + --fast --strict-tcb ⇒
        REJECTED strict_fast_path_refused — le cache ne court-circuite
        JAMAIS la garde stricte (le trou fail-open constaté en démo)."""
        import io
        import lean_judge
        spec = self._warm_cache()
        os.environ["AEGIS_STRICT_TCB"] = "1"
        try:
            with mock.patch.object(lean_judge, "run_lean",
                                   side_effect=self._fake_lean), \
                    mock.patch.object(self.pipeline, "_tcb_orig_run_lean",
                                      side_effect=self._fake_lean), \
                    mock.patch("sys.stderr", new=io.StringIO()) as err:
                res = self.pipeline.optimize(spec, [0, 1, 2, 5, 7, 9], 1,
                                             name="tcachewarm", max_cost=12,
                                             width=64, fast=True,
                                             use_cache=True, verbose=False)
        finally:
            os.environ.pop("AEGIS_STRICT_TCB", None)
        self.assertEqual(res["status"], "FAILED")
        lines = [l for l in err.getvalue().splitlines()
                 if l.startswith("[TCB] pipeline tcachewarm")]
        self.assertEqual(len(lines), 1)
        self.assertIn("verdict=REJECTED(reason=strict_fast_path_refused)",
                      lines[0])

    def test_cache_hit_without_strict_is_cached_with_tcb_line(self):
        """T2 : cache chaud SANS strict ⇒ CACHED (exit 0 côté CLI) et la
        ligne [TCB] pipeline est PRÉSENTE (sinon on ne sait pas si la garde
        a tourné)."""
        import io
        import lean_judge
        spec = self._warm_cache()
        strict_saved = os.environ.pop("AEGIS_STRICT_TCB", None)
        try:
            with mock.patch.object(lean_judge, "run_lean",
                                   side_effect=self._fake_lean), \
                    mock.patch.object(self.pipeline, "_tcb_orig_run_lean",
                                      side_effect=self._fake_lean), \
                    mock.patch("sys.stderr", new=io.StringIO()) as err:
                res = self.pipeline.optimize(spec, [0, 1, 2, 5, 7, 9], 1,
                                             name="tcachewarm", max_cost=12,
                                             width=64, fast=True,
                                             use_cache=True, verbose=False)
        finally:
            if strict_saved is not None:
                os.environ["AEGIS_STRICT_TCB"] = strict_saved
        self.assertIn(res["status"], ("CACHED", "CACHED_EXHAUSTIVE"))
        lines = [l for l in err.getvalue().splitlines()
                 if l.startswith("[TCB] pipeline tcachewarm")]
        self.assertEqual(len(lines), 1)
        self.assertIn("verdict=CACHED", lines[0])

    def test_exhaustive_run_ignores_fast_cache_and_replaces_it(self):
        import io
        import lean_judge
        spec = self._warm_cache(name="tcacheexhaustive")
        os.environ.pop("AEGIS_STRICT_TCB", None)
        with mock.patch.object(lean_judge, "run_lean",
                               side_effect=self._fake_lean), \
                mock.patch.object(self.pipeline, "_tcb_orig_run_lean",
                                  side_effect=self._fake_lean), \
                mock.patch.object(self.pipeline, "symbolic_equiv_ir_status",
                                  return_value=("UNSAT", None)), \
                mock.patch("sys.stderr", new=io.StringIO()):
            result = self.pipeline.optimize(
                spec, [0, 1, 2, 5, 7, 9], 1, name="tcacheexhaustive",
                max_cost=12, width=64, fast=False, use_cache=True,
                verbose=False)
            cached = self.pipeline.optimize(
                spec, [0, 1, 2, 5, 7, 9], 1, name="tcacheexhaustive",
                max_cost=12, width=64, fast=False, use_cache=True,
                verbose=False)
        self.assertEqual(result["status"], "PROVED")
        self.assertEqual(cached["status"], "CACHED_EXHAUSTIVE")

    def test_cold_cache_fast_strict_is_refused(self):
        """T3 : cache FROID + --fast --strict-tcb ⇒ le PROVED fast-path est
        refusé à la jonction PROVED (garde existante, non cache)."""
        import io
        import lean_judge
        spec = parse_spec_ir("mul:0,4")
        os.environ["AEGIS_STRICT_TCB"] = "1"
        try:
            with mock.patch.object(lean_judge, "run_lean",
                                   side_effect=self._fake_lean), \
                    mock.patch.object(self.pipeline, "_tcb_orig_run_lean",
                                      side_effect=self._fake_lean), \
                    mock.patch.object(self.pipeline, "symbolic_equiv_ir_status",
                                      return_value=("UNSAT", None)), \
                    mock.patch("sys.stderr", new=io.StringIO()) as err:
                res = self.pipeline.optimize(spec, [0, 1, 2, 5, 7, 9], 1,
                                             name="tcachecold", max_cost=12,
                                             width=64, fast=True,
                                             use_cache=True, verbose=False)
        finally:
            os.environ.pop("AEGIS_STRICT_TCB", None)
        self.assertEqual(res["status"], "FAILED")
        lines = [l for l in err.getvalue().splitlines()
                 if l.startswith("[TCB] pipeline tcachecold")]
        self.assertEqual(len(lines), 1)
        self.assertIn("verdict=REJECTED(reason=strict_fast_path_refused)",
                      lines[0])

    def test_audit_record_pending_label_not_reject(self):
        """Un audit non final (artefact absent) est émis PENDING — REJECT est
        réservé aux décisions négatives définitives (bloquant 1)."""
        import io
        with mock.patch("sys.stderr", new=io.StringIO()) as fake:
            self.pipeline._tcb_record_audit(
                "certify_ex", "aegis_x", "OK", None, ["artifact_absent"],
                0.5, pending="PENDING")
        line = fake.getvalue()
        self.assertIn("audit=PENDING(artifact_absent)", line)
        self.assertNotIn("REJECT", line)

    def test_audit_record_reject_reserved_to_final_negative(self):
        import io
        with mock.patch("sys.stderr", new=io.StringIO()) as fake:
            self.pipeline._tcb_record_audit(
                "certify_ex", "aegis_x", "OK", False, ["sorry_axiom"], 0.5)
        line = fake.getvalue()
        self.assertIn("audit=REJECT sorry_axiom", line)

    def test_failed_result_emits_pipeline_rejected_line(self):
        """Bloquant 2 : la ligne [TCB] pipeline est émise AUSSI sur FAILED
        (sinon impossible de savoir si le TCB a intercepté quelque chose).
        `add:0,1` coûte 1 avec max_cost=1 : AUCUN candidat strictement
        meilleur n'existe → FAILED déterministe, avec ou sans Lean/Bitwuzla
        (un PROVED exigerait un coût < 1 : programme vide impossible)."""
        import io
        spec = parse_spec_ir("add:0,1")
        with mock.patch("sys.stderr", new=io.StringIO()) as fake:
            res = self.pipeline.optimize(spec, [0, 1], 1, name="tcb_fail_line",
                                         max_cost=1, width=64,
                                         use_cache=False, verbose=False)
        self.assertEqual(res["status"], "FAILED")
        lines = [l for l in fake.getvalue().splitlines()
                 if l.startswith("[TCB] pipeline tcb_fail_line")]
        self.assertEqual(len(lines), 1)
        self.assertIn("verdict=REJECTED(reason=", lines[0])


class TestPipelineIntegration(GuardCase):
    def setUp(self):
        super().setUp()
        import pipeline
        self.pipeline = pipeline

    def test_hooks_installed(self):
        self.assertTrue(self.pipeline._tcb_hooks_installed)
        self.assertIs(self.pipeline.run_lean, self.pipeline._tcb_audit_run_lean)
        self.assertIs(self.pipeline.certify_ex, self.pipeline._tcb_audit_certify_ex)

    def test_run_lean_wrapper_downgrades_tampered_artifact(self):
        src = _lean_src("twrap")

        def fake_orig(code, path, arity=1, keep=False, timeout=300):
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(src + "\n-- tampered\n")
            return ("OK", _lean_out("twrap"), 0.01)

        path = os.path.join(self.tmp.name, "aegis_twrap.lean")
        with mock.patch.object(self.pipeline, "_tcb_orig_run_lean", side_effect=fake_orig):
            status, info, _dt = self.pipeline._tcb_audit_run_lean(src, path, 1)
        self.assertEqual(status, "FAIL")
        self.assertIn("tcb_guard proof rejected", info)
        self.assertFalse(os.path.exists(path))

    def test_run_lean_wrapper_accepts_healthy_artifact(self):
        src = _lean_src("tok")

        def fake_orig(code, path, arity=1, keep=False, timeout=300):
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(code)
            return ("OK", _lean_out("tok"), 0.01)

        path = os.path.join(self.tmp.name, "aegis_tok.lean")
        with mock.patch.object(self.pipeline, "_tcb_orig_run_lean", side_effect=fake_orig):
            status, _info, _dt = self.pipeline._tcb_audit_run_lean(src, path, 1, keep=True)
        self.assertEqual(status, "OK")
        self.assertTrue(os.path.exists(path))

    def test_certify_ex_wrapper_downgrades(self):
        name = "tcx"
        targ = prog_to_lean(parse_spec_ir("add:0,0"), [0, 1], 1, None, 64)
        cand = prog_to_lean([("shl", 0, 2, 0, 1)], [0, 1], 1, None, 64)

        def fake_orig(n, t, c, a, path=None, timeout=300, width=64,
                      nat_facts=None, proof_mode="auto", keep=False):
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(lean_judge.build_lean(n, t, c, a, width=width) + "\n-- x\n")
            return ("OK", _lean_out(n), 0.01, None)

        path = os.path.join(self.tmp.name, "aegis_tcx.lean")
        with mock.patch.object(self.pipeline, "_tcb_orig_certify_ex", side_effect=fake_orig):
            status, info, _dt, _mode = self.pipeline._tcb_audit_certify_ex(
                name, targ, cand, 1, path=path, width=64)
        self.assertEqual(status, "FAIL")
        self.assertIn("tcb_guard proof rejected", info)

    def test_wrapper_cleanup_true_removes_artifact_after_audit(self):
        """B3 (review 0.2.0) : cleanup=True (DÉFAUT) — l'artefact audité est
        supprimé après l'audit (sauf AEGIS_KEEP_LEAN=1)."""
        import io
        name = "tclean1"
        targ, cand = "(x + x)", "(x <<< 1)"
        path = os.path.join(self.tmp.name, f"aegis_{name}.lean")

        def fake_orig(n, t, c, a, path=None, timeout=300, width=64,
                      nat_facts=None, proof_mode="auto", keep=False):
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(lean_judge.build_lean(n, t, c, a, width=width))
            return ("OK", _lean_out(n), 0.01, None)

        self.assertTrue(
            "cleanup=True" in
            self.pipeline._tcb_audit_certify_ex.__doc__ or
            "cleanup` (défaut" in self.pipeline._tcb_audit_certify_ex.__doc__)
        with mock.patch.object(self.pipeline, "_tcb_orig_certify_ex",
                               side_effect=fake_orig), \
                mock.patch("sys.stderr", new=io.StringIO()):
            status, _info, _dt, _mode = self.pipeline._tcb_audit_certify_ex(
                name, targ, cand, 1, path=path, width=64)
        self.assertEqual(status, "OK")
        self.assertFalse(os.path.exists(path))

    def test_wrapper_cleanup_false_keeps_artifact(self):
        """B3 (review 0.2.0) : cleanup=False (juge Ω) — l'artefact audité
        SURVIT, le propriétaire ré-audit lui-même le fichier conservé."""
        import io
        name = "tclean2"
        targ, cand = "(x + x)", "(x <<< 1)"
        path = os.path.join(self.tmp.name, f"aegis_{name}.lean")

        def fake_orig(n, t, c, a, path=None, timeout=300, width=64,
                      nat_facts=None, proof_mode="auto", keep=False):
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(lean_judge.build_lean(n, t, c, a, width=width))
            return ("OK", _lean_out(n), 0.01, None)

        with mock.patch.object(self.pipeline, "_tcb_orig_certify_ex",
                               side_effect=fake_orig), \
                mock.patch("sys.stderr", new=io.StringIO()):
            status, _info, _dt, _mode = self.pipeline._tcb_audit_certify_ex(
                name, targ, cand, 1, path=path, width=64, cleanup=False)
        self.assertEqual(status, "OK")
        self.assertTrue(os.path.exists(path))
        with open(path, "r", encoding="utf-8") as handle:
            self.assertIn("theorem", handle.read())

    def test_golden_judge_proves_equivalent_pair(self):
        name = "tgold"
        spec = parse_spec_ir("add:0,0")
        cand = [("shl", 0, 2, 0, 1)]
        consts = [0, 1]

        def fake_orig(n, t, c, a, path=None, timeout=300, width=64,
                      nat_facts=None, proof_mode="auto", keep=False):
            code = lean_judge.build_lean(n, t, c, a, width=width)
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(code)
            return ("OK", _lean_out(n), 0.01, None)

        with mock.patch.object(self.pipeline, "_tcb_orig_certify_ex", side_effect=fake_orig), \
                mock.patch.object(self.pipeline, "symbolic_equiv_ir_status",
                                  return_value=("UNSAT", None)):
            verdict = self.pipeline._omega_golden_judge(spec, consts, cand, consts,
                                                        1, 64, name=name)
        self.assertEqual(verdict["status"], "PROVED")
        self.assertTrue(verdict["diff_check"]["passed"])
        self.assertEqual(verdict["diff_check"]["lanes"], 176)
        self.assertTrue(verdict["bitwuzla"]["passed"])
        self.assertTrue(verdict["lean"]["passed"])
        self.assertEqual(len(verdict["lean"]["proof_sha256"]), 64)

    def test_golden_judge_rejects_non_equivalent(self):
        spec = parse_spec_ir("add:0,0")
        cand = [("xor", 0, 0, 0, 0)]
        with mock.patch.object(self.pipeline, "_tcb_orig_certify_ex",
                               side_effect=AssertionError("Lean ne doit pas être appelé")):
            verdict = self.pipeline._omega_golden_judge(spec, [0, 1], cand, [0, 1], 1, 64)
        self.assertEqual(verdict["status"], "FAILED")
        self.assertFalse(verdict["diff_check"]["passed"])
        self.assertFalse(verdict["lean"]["passed"])

    def test_golden_judge_bitwuzla_unknown_not_promoted_by_bitwuzla(self):
        spec = parse_spec_ir("add:0,0")
        cand = [("shl", 0, 2, 0, 1)]
        with mock.patch.object(self.pipeline, "symbolic_equiv_ir_status",
                               return_value=("UNKNOWN", None)), \
                mock.patch.object(self.pipeline, "_tcb_orig_certify_ex",
                                  return_value=("TIMEOUT", None, 0.01, None)):
            verdict = self.pipeline._omega_golden_judge(spec, [0, 1], cand, [0, 1], 1, 64)
        self.assertFalse(verdict["bitwuzla"]["passed"])
        self.assertNotIn(verdict["status"], tg.SUCCESS_STATUSES)

    def test_golden_judge_rejects_malformed_ir(self):
        verdict = self.pipeline._omega_golden_judge(
            [("add", 0, 9, 0, 0)], [0, 1], [("add", 0, 0, 0, 0)], [0, 1], 1, 64)
        self.assertEqual(verdict["status"], "REJECTED")
        self.assertIn("reg_forward", verdict["codes"])

    def test_envelope_roundtrip_and_text_judge(self):
        spec = parse_spec_ir("add:0,0")
        cand = [("shl", 0, 2, 0, 1)]
        env_s = self.pipeline._omega_envelope(spec, [0, 1], 1, 64)
        env_c = self.pipeline._omega_envelope(cand, [0, 1], 1, 64)
        self.assertEqual(self.pipeline._omega_decode(env_s), (spec, [0, 1], 1, 64))
        bad = self.pipeline._omega_judge_text("not json", env_c, 64)
        self.assertEqual(bad["status"], "REJECTED")

    def test_generators_use_real_signatures(self):
        spec = parse_spec_ir("mul:0,3")
        consts = [0, 1, 7]
        env = self.pipeline._omega_envelope(spec, consts, 1, 64)
        got = self.pipeline._omega_gen_egraph(env, 64, 4, random.Random(0), {})
        self.assertIsInstance(got, list)
        for text in got:
            prog, cc, n, w = self.pipeline._omega_decode(text)
            self.assertTrue(tg.validate_ir(prog, cc, n, w)["ok"])
        slices = self.pipeline._omega_slicer(env, 64)
        self.assertIsInstance(slices, list)
        diag = self.pipeline._omega_diagnose(env, 64)
        self.assertIn("codes", diag)

    def test_optimize_spec_guard_preserves_existing_diagnosis(self):
        """Le garde SIMD existant passe AVANT tcb_guard : diagnostic inchangé."""
        spec = parse_spec_ir("mul:0,4") + [("vadd32", 5, 6, 0, 0)]
        res = self.pipeline.optimize(spec, [0, 1, 2, 5, 7, 9], 1,
                                     name="tcb_diag", width=64,
                                     use_cache=False, verbose=False)
        self.assertEqual(res["status"], "FAILED")
        self.assertEqual(res["diagnosis"]["code"], "MISSING_MAGIC_CONST")

    def test_omega_exit_code_fail_closed(self):
        self.assertEqual(self.pipeline.omega_exit_code(
            {"outcome": "verified", "tcb_guard": {"ok": True}}), 0)
        self.assertEqual(self.pipeline.omega_exit_code(
            {"outcome": "verified", "tcb_guard": {"ok": False}}), 2)
        self.assertEqual(self.pipeline.omega_exit_code({"outcome": "not_proved"}), 1)

    @unittest.skipUnless(HAVE_LEAN, "lean indisponible")
    def test_real_lean_proof_passes_guard(self):
        spec = parse_spec_ir("add:0,0")
        cand = [("shl", 0, 2, 0, 1)]
        verdict = self.pipeline._omega_golden_judge(spec, [0, 1], cand, [0, 1],
                                                    1, 64, name="tcb_real")
        self.assertIn(verdict["status"], ("PROVED", "FAILED", "UNKNOWN"))
        if verdict["status"] == "PROVED":
            audited = tg.audit_lean_proof(verdict["lean"]["proof_path"], "",
                                          lean_code=None)
            self.assertEqual(audited["sha256"], verdict["lean"]["proof_sha256"])


if __name__ == "__main__":
    unittest.main()