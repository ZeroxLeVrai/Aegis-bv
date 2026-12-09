"""Tests du scanner de constantes : statuts honnêtes, jamais de coût inventé."""

import io
import json
import os
import sys
import unittest
from contextlib import redirect_stdout
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from menu_v13 import scan_constant  # noqa: E402
from ir import parse_spec_ir, prog_cost  # noqa: E402


def boom(*_a, **_k):
    raise AssertionError("le moteur ne doit pas être appelé pour k=0/1")


class TestTrivialConstants(unittest.TestCase):
    def test_k0_is_zero(self):
        status, cost, prog = scan_constant(0, engine_fn=boom, verify_fn=boom)
        self.assertEqual((status, cost, prog), ("ZERO", 0, None))

    def test_k1_is_identity(self):
        status, cost, prog = scan_constant(1, engine_fn=boom, verify_fn=boom)
        self.assertEqual((status, cost, prog), ("IDENTITY", 0, None))


class TestPoolAndRegister(unittest.TestCase):
    def test_k45_uses_dynamic_register_and_shift_pool(self):
        calls = []

        def fake_engine(spec, consts, n_inputs, **kw):
            calls.append((spec, consts, n_inputs, kw))
            return (None, 0, "BUDGET_EXHAUSTED")

        scan_constant(45, engine_fn=fake_engine, verify_fn=boom)
        spec, consts, n_inputs, kw = calls[0]
        self.assertEqual(n_inputs, 1)
        self.assertIn(45, consts)
        self.assertEqual(len(consts), 64)
        self.assertEqual(set(consts), set(range(64)))
        k_reg = 1 + consts.index(45)
        self.assertEqual(spec, parse_spec_ir(f"mul:0,{k_reg}"))
        self.assertEqual(kw.get("threads"), 1)

    def test_k300_appends_k_to_pool(self):
        calls = []

        def fake_engine(spec, consts, n_inputs, **kw):
            calls.append((spec, consts, n_inputs, kw))
            return (None, 0, "BUDGET_EXHAUSTED")

        scan_constant(300, engine_fn=fake_engine, verify_fn=boom)
        spec, consts, _n, _kw = calls[0]
        self.assertEqual(len(consts), 65)
        self.assertEqual(set(consts), set(range(64)) | {300})
        k_reg = 1 + consts.index(300)
        self.assertEqual(spec, parse_spec_ir(f"mul:0,{k_reg}"))

    def test_found_candidate_is_cost_recomputed_and_verified(self):
        prog = [("shl", 0, 2, 0, 3), ("add", 3, 0, 0, 0)]

        def fake_engine(spec, consts, n_inputs, **kw):
            return (prog, None, "FOUND")

        seen = {}

        def fake_verify(cand, spec, consts, n_inputs, **kw):
            seen["cand"] = cand
            seen["spec"] = spec
            seen["consts"] = consts
            return (True, None)

        status, cost, out = scan_constant(45, engine_fn=fake_engine,
                                          verify_fn=fake_verify)
        self.assertEqual(status, "EQUIVALENT_PROVED")
        self.assertEqual(cost, prog_cost(prog))
        self.assertEqual(out, prog)
        self.assertEqual(seen["cand"], prog)
        self.assertIn(45, seen["consts"])

    def test_rejected_candidate_is_reported_not_hidden(self):
        prog = [("add", 0, 1, 0, 0)]

        def fake_engine(spec, consts, n_inputs, **kw):
            return (prog, 1, "FOUND")

        status, cost, out = scan_constant(45, engine_fn=fake_engine,
                                          verify_fn=lambda *a, **k: (False, (1, 0)))
        self.assertEqual(status, "CANDIDATE_REJECTED")
        self.assertEqual(cost, prog_cost(prog))
        self.assertEqual(out, prog)


class TestHonestStatuses(unittest.TestCase):
    def test_timeout_is_not_converted_to_cost(self):
        status, cost, prog = scan_constant(
            45, engine_fn=lambda *a, **k: (None, 0, "TIMEOUT"))
        self.assertEqual((status, cost, prog), ("TIMEOUT", None, None))

    def test_budget_exhausted_is_not_exhausted_no_candidate(self):
        status, cost, prog = scan_constant(
            45, engine_fn=lambda *a, **k: (None, 0, "BUDGET_EXHAUSTED"))
        self.assertEqual((status, cost, prog), ("BUDGET_EXHAUSTED", None, None))

    def test_heuristic_dedup_is_incomplete_search(self):
        status, cost, prog = scan_constant(
            45, engine_fn=lambda *a, **k:
                (None, 0, "EXHAUSTED_WITH_HEURISTIC_DEDUP"))
        self.assertEqual((status, cost, prog),
                         ("NOT_FOUND_WITHIN_BUDGET", None, None))

    def test_engine_exception_is_error(self):
        def broken(*_a, **_k):
            raise RuntimeError("boom")
        status, cost, prog = scan_constant(45, engine_fn=broken)
        self.assertEqual(status, "ERROR")

    def test_no_cost_5_fallback_anywhere(self):
        """Aucun chemin ne doit produire le coût bidon 5 (bug V13.1)."""
        for engine_status in ("TIMEOUT", "BUDGET_EXHAUSTED",
                              "EXHAUSTED_WITH_HEURISTIC_DEDUP",
                              "EXHAUSTED_NO_CANDIDATE", "ERROR"):
            status, cost, _p = scan_constant(
                45, engine_fn=lambda *a, _s=engine_status, **k: (None, 0, _s))
            self.assertNotEqual(cost, 5, msg=engine_status)


class TestMenuText(unittest.TestCase):
    def _source(self):
        with open(os.path.join(ROOT, "menu.py"), encoding="utf-8") as f:
            return f.read()

    def _fr_locale(self):
        with open(os.path.join(ROOT, "locales", "fr", "strings.json"),
                  encoding="utf-8") as f:
            return json.load(f)

    def test_no_optimal_promise(self):
        src = self._source()
        fr = self._fr_locale()
        fr_text = "\n".join(fr.values())
        self.assertNotIn("coût optimal de x*k", src)
        self.assertNotIn("coût optimal de x*k", fr_text)
        self.assertIn("coût candidat", fr_text)
        self.assertIn("BORNÉE", fr_text)

    def test_about_is_mode_6(self):
        src = self._source()
        fr = self._fr_locale()
        self.assertIn('banner(tr("menu.mode6_banner"))', src)
        self.assertTrue(fr["menu.mode6_banner"].startswith("MODE 6"))
        self.assertNotIn("MODE 5 — À PROPOS", src)
        self.assertNotIn("MODE 5 — À PROPOS", "\n".join(fr.values()))

    def test_menu_label_mentions_candidate(self):
        fr = self._fr_locale()
        self.assertIn("coût candidat de x*k", fr["menu.entry5"])
        self.assertIn("coût candidat de x*k", fr["menu.mode5_banner"])


class TestModeScanConstsOutput(unittest.TestCase):
    def test_output_says_candidate_not_optimal(self):
        import menu_v13

        def fake_engine(spec, consts, n_inputs, **kw):
            return ([("shl", 0, 2, 0, 3), ("add", 3, 0, 0, 0)], None, "FOUND")

        fake_verify = lambda *a, **k: (True, None)

        with mock.patch("builtins.input", side_effect=["2", "2"]), \
                mock.patch("menu_v13.scan_constant",
                           side_effect=lambda k, **kw:
                               scan_constant(k, engine_fn=fake_engine,
                                             verify_fn=fake_verify)):
            buf = io.StringIO()
            with redirect_stdout(buf):
                menu_v13.mode_scan_consts()
        out = buf.getvalue()
        self.assertIn("candidat", out.lower())
        self.assertNotIn("coût optimal", out.lower())
        self.assertIn("n'est pas établie", out.lower())
        self.assertIn("PAS", out)


if __name__ == "__main__":
    unittest.main()
