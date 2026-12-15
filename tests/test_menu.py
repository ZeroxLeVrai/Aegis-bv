"""Tests menu : bannière MODE 6, entrées négatives rejetées, scanner honnête."""

import io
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

import menu  # noqa: E402


class TestAboutBanner(unittest.TestCase):
    def test_about_announces_mode_6(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            menu.mode_about()
        self.assertIn("MODE 6", buf.getvalue())

    def test_menu_has_six_entries(self):
        self.assertEqual(len(menu.MODES), 6)
        for key in "123456":
            self.assertIn(key, menu.MODES)


class TestAskInt(unittest.TestCase):
    def test_negative_rejected(self):
        with mock.patch("builtins.input", side_effect=["-5", "7"]):
            self.assertEqual(menu.ask_int("n : "), 7)

    def test_negative_with_default_retry(self):
        with mock.patch("builtins.input", side_effect=["-3", ""]):
            self.assertEqual(menu.ask_int("n : ", default=9), 9)

    def test_invalid_then_valid(self):
        with mock.patch("builtins.input", side_effect=["abc", "12"]):
            self.assertEqual(menu.ask_int("n : "), 12)

    def test_hex_accepted(self):
        with mock.patch("builtins.input", side_effect=["0x1F"]):
            self.assertEqual(menu.ask_int("n : "), 31)


class TestScannerClassification(unittest.TestCase):
    def test_k0_k1_classified_without_engine(self):
        def boom(*_a, **_k):
            raise AssertionError("moteur appelé pour un cas trivial")
        self.assertEqual(menu.scan_constant(0, engine_fn=boom)[0], "ZERO")
        self.assertEqual(menu.scan_constant(1, engine_fn=boom)[0],
                         "IDENTITY")

    def test_found_candidate_reported_as_candidate(self):
        prog = [("shl", 0, 2, 0, 3), ("add", 3, 0, 0, 0)]
        status, cost, out = menu.scan_constant(
            45, engine_fn=lambda *a, **k: (prog, None, "FOUND"),
            verify_fn=lambda *a, **k: (True, None))
        self.assertEqual(status, "EQUIVALENT_PROVED")
        self.assertEqual(cost, 2)
        self.assertEqual(out, prog)


class TestMenuTextHonesty(unittest.TestCase):
    def test_scan_menu_says_candidate(self):
        buf = io.StringIO()
        with mock.patch("builtins.input", side_effect=["1", "1"]), \
                mock.patch("menu.scan_constant", return_value=("ZERO", 0, None)), \
                redirect_stdout(buf):
            menu.mode_scan_consts()
        out = buf.getvalue().lower()
        self.assertIn("candidat", out)
        self.assertIn("bornée", out)
        self.assertNotIn("coût optimal", out)

    def test_docstring_has_no_optimal_claim(self):
        with open(os.path.join(ROOT, "menu.py"), encoding="utf-8") as f:
            src = f.read()
        self.assertNotIn("recherche exhaustive", src)


class TestRunDemoCacheStatuses(unittest.TestCase):
    """run_demo doit compter comme succès TOUS les statuts livrables
    (PROVED, CACHED, CACHED_EXHAUSTIVE) — bug 0.5.2 : une démo rejouée
    depuis le cache était comptée 0/4."""

    def _run(self, status, code=0):
        import colab_setup
        import json
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            old = os.getcwd()
            os.chdir(td)
            try:
                with open("demo.json", "w", encoding="utf-8") as f:
                    json.dump({"result": {"status": status}}, f)
                def fake_cli(args):
                    with open("demo.json", "w", encoding="utf-8") as f:
                        json.dump({"result": {"status": status}}, f)
                    return code
                cli_mod = mock.MagicMock()
                cli_mod.main = fake_cli
                with mock.patch.dict(sys.modules, {"cli": cli_mod}):
                    buf = io.StringIO()
                    with redirect_stdout(buf):
                        ok = colab_setup.run_demo("demo", ["--expr", "x"])
                return ok, buf.getvalue()
            finally:
                os.chdir(old)

    def test_cached_exhaustive_counts_as_success(self):
        ok, out = self._run("CACHED_EXHAUSTIVE")
        self.assertTrue(ok)
        self.assertIn("CACHED_EXHAUSTIVE", out)

    def test_cached_and_proved_count_as_success(self):
        self.assertTrue(self._run("PROVED")[0])
        self.assertTrue(self._run("CACHED")[0])

    def test_failure_not_counted(self):
        self.assertFalse(self._run("FAILED")[0])
        self.assertFalse(self._run("CACHED_EXHAUSTIVE", code=1)[0])
        self.assertFalse(self._run("CANDIDATE")[0])


if __name__ == "__main__":
    unittest.main()
