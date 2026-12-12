"""Tests Colab : installation qui échoue VRAIMENT, statuts honnêtes."""

import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import colab_setup  # noqa: E402


class TestShellStrictness(unittest.TestCase):
    def test_failing_command_raises(self):
        with self.assertRaises(subprocess.CalledProcessError):
            colab_setup.sh("exit 3")

    def test_missing_command_raises(self):
        with self.assertRaises(subprocess.CalledProcessError):
            colab_setup.sh("commande_inexistante_v13_test")

    def test_successful_command_returns(self):
        r = colab_setup.sh("true")
        self.assertEqual(r.returncode, 0)


class TestVersionChecks(unittest.TestCase):
    def test_tool_paths_persist_for_subsequent_shells(self):
        with tempfile.TemporaryDirectory() as home, \
                mock.patch.object(colab_setup, "HOME", home), \
                mock.patch.dict(os.environ, {"PATH": "/usr/bin"}):
            with open(os.path.join(home, ".bashrc"), "w",
                      encoding="utf-8") as handle:
                handle.write("# existing config\n")
            colab_setup._persist_tool_path()
            colab_setup._persist_tool_path()
            for profile in (".bashrc", ".profile"):
                with open(os.path.join(home, profile), encoding="utf-8") as f:
                    contents = f.read()
                self.assertEqual(contents.count("# Aegis-bv toolchain PATH"), 1)
                self.assertIn(os.path.join(home, ".elan", "bin"), contents)
                self.assertIn(os.path.join(home, ".cargo", "bin"), contents)
            self.assertTrue(os.environ["PATH"].startswith(
                os.path.join(home, ".elan", "bin")))

    def test_missing_lean_is_not_ok(self):
        with mock.patch.object(colab_setup.shutil, "which", return_value=None):
            self.assertFalse(colab_setup._lean_version_ok())

    def test_wrong_lean_version_is_not_ok(self):
        def fake_run(*a, **k):
            r = mock.Mock()
            r.stdout = "Lean (version 4.9.0)"
            r.stderr = ""
            r.returncode = 0
            return r
        with mock.patch.object(colab_setup.shutil, "which",
                               return_value="/usr/bin/lean"), \
                mock.patch.object(colab_setup.subprocess, "run",
                                  side_effect=fake_run):
            self.assertFalse(colab_setup._lean_version_ok())

    def test_correct_lean_version_is_ok(self):
        def fake_run(*a, **k):
            r = mock.Mock()
            r.stdout = "Lean (version 4.28.0, x86_64)"
            r.stderr = ""
            r.returncode = 0
            return r
        with mock.patch.object(colab_setup.shutil, "which",
                               return_value="/usr/bin/lean"), \
                mock.patch.object(colab_setup.subprocess, "run",
                                  side_effect=fake_run):
            self.assertTrue(colab_setup._lean_version_ok())

    def test_install_all_raises_on_bad_lean(self):
        with mock.patch.object(colab_setup, "_lean_version_ok",
                               return_value=False), \
                mock.patch.object(colab_setup, "sh",
                                  side_effect=subprocess.CalledProcessError(
                                      1, "elan")), \
                self.assertRaises((RuntimeError,
                                   subprocess.CalledProcessError)):
            colab_setup.install_all()


class TestRunDemoStatuses(unittest.TestCase):
    def test_fourth_demo_is_certifiable_udiv3(self):
        name, args = colab_setup.DEMOS[3]
        self.assertEqual(name, "udiv3")
        self.assertIn("--spec", args)
        self.assertIn("udiv:0,3", args)

    def _run_demo(self, tmp, status, code):
        with open(os.path.join(tmp, "demo.json"), "w") as f:
            json.dump({"result": {"status": status}}, f)
        buf = io.StringIO()
        with mock.patch.dict(os.environ, {"PATH": os.environ["PATH"]}), \
                mock.patch.object(sys, "argv", ["colab_setup.py"]), \
                mock.patch("cli.main", return_value=code), \
                redirect_stdout(buf):
            return colab_setup.run_demo("demo", ["--expr", "(x + x)"])

    def test_failed_is_not_success(self):
        tmp = tempfile.mkdtemp(prefix="v13_colab_")
        old = os.getcwd()
        try:
            os.chdir(tmp)
            self.assertFalse(self._run_demo(tmp, "FAILED", 0))
            self.assertFalse(self._run_demo(tmp, "FAILED", 2))
        finally:
            os.chdir(old)
            shutil.rmtree(tmp, ignore_errors=True)

    def test_proved_exit0_is_success(self):
        tmp = tempfile.mkdtemp(prefix="v13_colab_")
        old = os.getcwd()
        try:
            os.chdir(tmp)
            self.assertTrue(self._run_demo(tmp, "PROVED", 0))
            self.assertTrue(self._run_demo(tmp, "CACHED", 0))
        finally:
            os.chdir(old)
            shutil.rmtree(tmp, ignore_errors=True)

    def test_proved_with_error_code_is_failure(self):
        tmp = tempfile.mkdtemp(prefix="v13_colab_")
        old = os.getcwd()
        try:
            os.chdir(tmp)
            self.assertFalse(self._run_demo(tmp, "PROVED", 3))
        finally:
            os.chdir(old)
            shutil.rmtree(tmp, ignore_errors=True)

    def test_timeout_is_failure(self):
        tmp = tempfile.mkdtemp(prefix="v13_colab_")
        old = os.getcwd()
        try:
            os.chdir(tmp)
            self.assertFalse(self._run_demo(tmp, "TIMEOUT", 0))
        finally:
            os.chdir(old)
            shutil.rmtree(tmp, ignore_errors=True)

    def test_failed_message_is_honest(self):
        tmp = tempfile.mkdtemp(prefix="v13_colab_")
        old = os.getcwd()
        try:
            os.chdir(tmp)
            buf = io.StringIO()
            with open("demo.json", "w") as f:
                json.dump({"result": {"status": "FAILED"}}, f)
            with mock.patch("cli.main", return_value=0), \
                    redirect_stdout(buf):
                colab_setup.run_demo("demo", ["--expr", "(x + x)"])
            out = buf.getvalue()
            self.assertIn("ne prouve PAS", out)
            self.assertNotIn("déjà optimal", out)
        finally:
            os.chdir(old)
            shutil.rmtree(tmp, ignore_errors=True)


class TestBoot(unittest.TestCase):
    """Amorce Colab une-commande (boot.py)."""

    def test_have_repo_detects_launcher(self):
        import boot
        tmp = tempfile.mkdtemp(prefix="v13_boot_")
        try:
            self.assertFalse(boot.have_repo(tmp))
            with open(os.path.join(tmp, "menu.py"), "w") as f:
                f.write("#\n")
            self.assertTrue(boot.have_repo(tmp))
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def test_boot_targets_the_right_repo(self):
        import boot
        self.assertIn("ZeroxLeVrai", boot.REPO)
        self.assertTrue(boot.BRANCH)  # branche texte non vide
        self.assertIsInstance(boot.DIR, str)

    def test_final_table_renders_failed_and_proved(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            colab_setup._final_table(
                [("demo", True, ("PROVED", 2, "rust", 1.2), 3.0),
                 ("fail", False, ("FAILED", None, None, None), 1.0)], 4.0)
        out = buf.getvalue()
        self.assertIn("RÉCAPITULATIF", out)
        self.assertIn("PROVED", out)
        self.assertIn("FAILED", out)
        self.assertIn("aucun (pas de preuve)", out)


if __name__ == "__main__":
    unittest.main()
