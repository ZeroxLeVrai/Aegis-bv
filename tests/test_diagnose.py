"""Tests V22.2 — diagnostiqueur d'échec actionnable (diagnose.py).

Le diagnostiqueur ne change JAMAIS le statut (FAILED reste FAILED),
n'affaiblit aucun oracle, et aucune exception ne doit remonter.
"""
import io
import os
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from diagnose import (BUDGET_OR_TIMEOUT, MISSING_MAGIC_CONST,  # noqa: E402
                      PROVED_UNSAT_IN_SPACE, TRIVIAL_COST, _uses_magic_const,
                      diagnose_failure)
from ir import parse_spec_ir, prog_cost  # noqa: E402


def _stats(**kw):
    base = {"rust_status": None, "smt_status": None, "fast_skipped": False,
            "sketch": False, "max_cost": 4, "node_budget": 1_000_000,
            "engine_timeout": 60, "smt_time_budget": 30}
    base.update(kw)
    return base


class TestDiagnoseUnit(unittest.TestCase):
    # specs de coût > 1 (pas de TRIVIAL) sans constante magique
    PLAIN = parse_spec_ir("add:0,1;xor:2,3")
    MUL = parse_spec_ir("mul:0,4")  # x * consts[3] — constante magique

    def test_trivial_cost(self):
        spec = parse_spec_ir("xor:0,1")
        self.assertEqual(prog_cost(spec), 1)
        d = diagnose_failure(spec, [0, 1], 2, 64, 4, 0, _stats())
        self.assertEqual(d["code"], TRIVIAL_COST)
        self.assertEqual(d["hint_key"], "diagnose.trivial_cost")
        self.assertIsNone(d["suggestion"])

    def test_proved_unsat_rust(self):
        d = diagnose_failure(self.PLAIN, [0, 1], 4, 64, 3, 0,
                             _stats(rust_status="EXHAUSTED_NO_CANDIDATE"))
        self.assertEqual(d["code"], PROVED_UNSAT_IN_SPACE)
        self.assertEqual(d["suggestion"], "--free-consts 1")

    def test_proved_unsat_smt_no_candidate(self):
        d = diagnose_failure(self.PLAIN, [0, 1], 4, 64, 3, 0,
                             _stats(smt_status="NO_CANDIDATE"))
        self.assertEqual(d["code"], PROVED_UNSAT_IN_SPACE)

    def test_proved_unsat_smt_unsat(self):
        d = diagnose_failure(self.PLAIN, [0, 1], 4, 64, 3, 2,
                             _stats(smt_status="UNSAT"))
        self.assertEqual(d["code"], PROVED_UNSAT_IN_SPACE)
        self.assertEqual(d["suggestion"], "--free-consts 2")

    def test_fast_skipped_excludes_proved_unsat(self):
        # Rust/SMT non lancés (mode --fast) : pas d'épuisement démontré.
        d = diagnose_failure(self.PLAIN, [0, 1], 4, 64, 3, 0,
                             _stats(smt_status="NO_CANDIDATE",
                                    fast_skipped=True))
        self.assertNotEqual(d["code"], PROVED_UNSAT_IN_SPACE)
        self.assertIsNone(d["code"])

    def test_sketch_excludes_proved_unsat(self):
        # Une esquisse RESTREINT le générateur : NO_CANDIDATE n'est pas une
        # preuve d'absence.
        d = diagnose_failure(self.PLAIN, [0, 1], 4, 64, 3, 0,
                             _stats(smt_status="NO_CANDIDATE", sketch=True))
        self.assertNotEqual(d["code"], PROVED_UNSAT_IN_SPACE)

    def test_missing_magic_const(self):
        d = diagnose_failure(self.MUL, [0, 1, 2, 5], 1, 64, 4, 0, _stats())
        self.assertEqual(d["code"], MISSING_MAGIC_CONST)
        self.assertEqual(d["suggestion"], "--free-consts 1")

    def test_missing_magic_not_reported_with_free_consts(self):
        d = diagnose_failure(self.MUL, [0, 1, 2, 5], 1, 64, 4, 1, _stats())
        self.assertNotEqual(d["code"], MISSING_MAGIC_CONST)

    def test_budget_or_timeout_rust(self):
        for st in ("BUDGET_EXHAUSTED", "TIMEOUT", "RESOURCE_LIMIT"):
            d = diagnose_failure(self.PLAIN, [0, 1], 4, 64, 6, 0,
                                 _stats(rust_status=st))
            self.assertEqual(d["code"], BUDGET_OR_TIMEOUT, msg=st)
            self.assertEqual(d["suggestion"], "--exhaustive", msg=st)

    def test_budget_or_timeout_smt(self):
        for st in ("TIMEOUT", "UNKNOWN"):
            d = diagnose_failure(self.PLAIN, [0, 1], 4, 64, 6, 0,
                                 _stats(smt_status=st))
            self.assertEqual(d["code"], BUDGET_OR_TIMEOUT, msg=st)

    def test_budget_never_shadows_proved_unsat(self):
        # l'épuisement démontré gagne sur le budget SMT (ordre de priorité)
        d = diagnose_failure(self.PLAIN, [0, 1], 4, 64, 3, 0,
                             _stats(rust_status="EXHAUSTED_NO_CANDIDATE",
                                    smt_status="TIMEOUT"))
        self.assertEqual(d["code"], PROVED_UNSAT_IN_SPACE)

    def test_no_diagnosis_when_undetermined(self):
        d = diagnose_failure(self.PLAIN, [0, 1], 4, 64, 6, 0, _stats())
        self.assertIsNone(d["code"])
        self.assertIsNone(d["hint_key"])

    def test_never_raises_on_garbage(self):
        for args in ((None, None, 1, 64, 4, 0, None),
                     (self.PLAIN, None, 1, 64, 4, 0, {}),
                     ([("weird",)], [], 0, 64, 4, 0, _stats(rust_status="X"))):
            d = diagnose_failure(*args)
            self.assertIsInstance(d, dict)
            self.assertIn("code", d)

    def test_codes_are_machine_data_never_translated(self):
        from i18n import set_lang, tr
        for lang in ("en", "fr"):
            set_lang(lang, persist=False)
            for code in (TRIVIAL_COST, PROVED_UNSAT_IN_SPACE,
                         MISSING_MAGIC_CONST, BUDGET_OR_TIMEOUT):
                self.assertEqual(tr(code), code,
                                 f"code diagnose traduit en {lang}: {code}")
        set_lang("fr", persist=False)


class TestUsesMagicConst(unittest.TestCase):
    def test_mul_by_const_is_magic(self):
        self.assertTrue(_uses_magic_const(parse_spec_ir("mul:0,4"),
                                          [0, 1, 2, 5], 1))

    def test_shift_amount_is_not_magic(self):
        # le montant de décalage est un usage ordinaire d'une constante
        self.assertFalse(_uses_magic_const(parse_spec_ir("shl:0,4"),
                                           [0, 1, 2, 5], 1))

    def test_const_le_1_is_not_magic(self):
        # xor par la constante 1 : usage ordinaire, pas une constante magique
        self.assertFalse(_uses_magic_const(parse_spec_ir("xor:0,2"),
                                           [0, 1], 1))


class TestPipelineHook(unittest.TestCase):
    def test_fail_keeps_failed_and_reports_diagnosis(self):
        # op SIMD en width=64 : échec immédiat et sans moteur — le
        # diagnostic doit être présent et le statut rester FAILED.
        import pipeline
        spec = parse_spec_ir("mul:0,4") + [("vadd32", 5, 6, 0, 0)]
        res = pipeline.optimize(spec, [0, 1, 2, 5, 7, 9], 1, name="diag_hook",
                                width=64, use_cache=False, verbose=False)
        self.assertEqual(res["status"], "FAILED")
        self.assertIn("diagnosis", res)
        self.assertEqual(res["diagnosis"]["code"], MISSING_MAGIC_CONST)

    def test_fail_trivial_spec_reports_trivial(self):
        import pipeline
        res = pipeline.optimize(parse_spec_ir("vadd32:0,1"), [0, 1], 2,
                                name="diag_trivial", width=64,
                                use_cache=False, verbose=False)
        self.assertEqual(res["status"], "FAILED")
        self.assertEqual(res["diagnosis"]["code"], TRIVIAL_COST)


class TestCliDisplay(unittest.TestCase):
    def test_failed_branch_prints_diagnosis_and_suggestion(self):
        import cli
        res = {"status": "FAILED", "cost": None, "spec_cost": 5,
               "stage": None, "prog": None, "consts": None, "lean": None,
               "lean_s": 0.0, "seconds": 0.1, "width": 64,
               "diagnosis": {"code": "MISSING_MAGIC_CONST",
                             "hint_key": "diagnose.missing_magic_const",
                             "params": {},
                             "suggestion": "--free-consts 1"}}
        buf = io.StringIO()
        with mock.patch.object(cli, "optimize", return_value=res), \
                mock.patch.object(sys, "stdout", buf):
            code = cli.main(["--expr", "(x * 5)", "--consts", "0,1,5",
                             "--no-cache"])
        self.assertEqual(code, 2)
        out = buf.getvalue()
        self.assertIn("MISSING_MAGIC_CONST", out)   # code machine NON traduit
        self.assertIn("--free-consts 1", out)

    def test_failed_branch_without_diagnosis_prints_no_header(self):
        import cli
        res = {"status": "FAILED", "cost": None, "spec_cost": 5,
               "stage": None, "prog": None, "consts": None, "lean": None,
               "lean_s": 0.0, "seconds": 0.1, "width": 64}
        buf = io.StringIO()
        with mock.patch.object(cli, "optimize", return_value=res), \
                mock.patch.object(sys, "stdout", buf):
            code = cli.main(["--expr", "(x * 5)", "--consts", "0,1,5",
                             "--no-cache"])
        self.assertEqual(code, 2)
        self.assertNotIn("diagnose", buf.getvalue())


class TestFastDefaultCli(unittest.TestCase):
    def test_fast_and_exhaustive_incompatible(self):
        import cli
        buf = io.StringIO()
        with mock.patch.object(sys, "stdout", buf):
            self.assertEqual(
                cli.main(["--expr", "(x + x)", "--fast", "--exhaustive"]), 2)
        captured = {}

        def fake_optimize(spec_prog, consts, n_inputs, **kw):
            captured["fast"] = kw.get("fast")
            return {"status": "FAILED", "cost": None, "spec_cost": 2,
                    "stage": None, "prog": None, "consts": None,
                    "lean": None, "lean_s": 0.0, "seconds": 0.0,
                    "width": kw.get("width", 64)}

        with mock.patch.object(cli, "optimize", side_effect=fake_optimize), \
                mock.patch.object(sys, "stdout", io.StringIO()):
            self.assertEqual(
                cli.main(["--expr", "(x * 5)", "--consts", "0,1,5",
                          "--exhaustive", "--no-cache"]), 2)
        self.assertIs(captured["fast"], False)

        with mock.patch.object(cli, "optimize", side_effect=fake_optimize), \
                mock.patch.object(sys, "stdout", io.StringIO()):
            self.assertEqual(
                cli.main(["--expr", "(x * 5)", "--consts", "0,1,5",
                          "--no-cache"]), 2)
        self.assertIs(captured["fast"], False)

        with mock.patch.object(cli, "optimize", side_effect=fake_optimize), \
                mock.patch.object(sys, "stdout", io.StringIO()):
            self.assertEqual(
                cli.main(["--expr", "(x * 5)", "--consts", "0,1,5",
                          "--fast", "--no-cache"]), 2)
        self.assertIs(captured["fast"], True)


if __name__ == "__main__":
    unittest.main()
