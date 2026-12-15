"""Tests 0.5.5 — épinglage du toolchain Lean (lean-toolchain + ELAN_TOOLCHAIN).

Bug constaté : un environnement dont le default elan est plus récent que
la version calibrée des preuves (4.37 vs 4.28) cassait 13 preuves
(`unsolved goals` — changement de comportement des tactics). Le dépôt
épingle désormais sa version : fichier `lean-toolchain` à la racine +
injection `ELAN_TOOLCHAIN` dans chaque subprocess `lean` (lean_judge,
lean_server). Ces tests vérifient le mécanisme sans Lean installé.
"""
import os
import sys
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (ROOT, os.path.join(ROOT, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lean_judge import _repo_lean_env  # noqa: E402


class TestLeanToolchainPin(unittest.TestCase):
    def test_lean_toolchain_file_exists(self):
        path = os.path.join(ROOT, "lean-toolchain")
        self.assertTrue(os.path.exists(path),
                        "lean-toolchain absent — les preuves ne sont plus "
                        "épinglées à leur version calibrée")
        with open(path, encoding="utf-8") as f:
            self.assertEqual(f.read().strip(), "leanprover/lean4:v4.28.0")

    def test_env_injects_pin_when_unset(self):
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("ELAN_TOOLCHAIN", None)
            env = _repo_lean_env()
        self.assertEqual(env, {"ELAN_TOOLCHAIN": "leanprover/lean4:v4.28.0"})

    def test_env_never_overrides_user_choice(self):
        with mock.patch.dict(os.environ,
                             {"ELAN_TOOLCHAIN": "leanprover/lean4:v4.9.0"}):
            self.assertEqual(_repo_lean_env(), {})

    def test_env_fail_soft_without_file(self):
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("ELAN_TOOLCHAIN", None)
            with mock.patch("builtins.open", side_effect=OSError):
                self.assertEqual(_repo_lean_env(), {})


if __name__ == "__main__":
    unittest.main()
