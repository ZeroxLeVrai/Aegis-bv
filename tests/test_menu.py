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

import menu_v13  # noqa: E402


class TestAboutBanner(unittest.TestCase):
    def test_about_announces_mode_6(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            menu_v13.mode_about()
        self.assertIn("MODE 6", buf.getvalue())

    def test_menu_has_six_entries(self):
        self.assertEqual(len(menu_v13.MODES), 6)
        for key in "123456":
            self.assertIn(key, menu_v13.MODES)


class TestAskInt(unittest.TestCase):
    def test_negative_rejected(self):
        with mock.patch("builtins.input", side_effect=["-5", "7"]):
            self.assertEqual(menu_v13.ask_int("n : "), 7)

    def test_negative_with_default_retry(self):
        with mock.patch("builtins.input", side_effect=["-3", ""]):
            self.assertEqual(menu_v13.ask_int("n : ", default=9), 9)

    def test_invalid_then_valid(self):
        with mock.patch("builtins.input", side_effect=["abc", "12"]):
            self.assertEqual(menu_v13.ask_int("n : "), 12)

    def test_hex_accepted(self):
        with mock.patch("builtins.input", side_effect=["0x1F"]):
            self.assertEqual(menu_v13.ask_int("n : "), 31)


class TestScannerClassification(unittest.TestCase):
    def test_k0_k1_classified_without_engine(self):
        def boom(*_a, **_k):
            raise AssertionError("moteur appelé pour un cas trivial")
        self.assertEqual(menu_v13.scan_constant(0, engine_fn=boom)[0], "ZERO")
        self.assertEqual(menu_v13.scan_constant(1, engine_fn=boom)[0],
                         "IDENTITY")

    def test_found_candidate_reported_as_candidate(self):
        prog = [("shl", 0, 2, 0, 3), ("add", 3, 0, 0, 0)]
        status, cost, out = menu_v13.scan_constant(
            45, engine_fn=lambda *a, **k: (prog, None, "FOUND"),
            verify_fn=lambda *a, **k: (True, None))
        self.assertEqual(status, "EQUIVALENT_PROVED")
        self.assertEqual(cost, 2)
        self.assertEqual(out, prog)


class TestMenuTextHonesty(unittest.TestCase):
    def test_scan_menu_says_candidate(self):
        buf = io.StringIO()
        with mock.patch("builtins.input", side_effect=["1", "1"]), \
                mock.patch("menu_v13.scan_constant", return_value=("ZERO", 0, None)), \
                redirect_stdout(buf):
            menu_v13.mode_scan_consts()
        out = buf.getvalue().lower()
        self.assertIn("candidat", out)
        self.assertIn("bornée", out)
        self.assertNotIn("coût optimal", out)

    def test_docstring_has_no_optimal_claim(self):
        with open(os.path.join(ROOT, "menu.py"), encoding="utf-8") as f:
            src = f.read()
        self.assertNotIn("recherche exhaustive", src)


if __name__ == "__main__":
    unittest.main()
