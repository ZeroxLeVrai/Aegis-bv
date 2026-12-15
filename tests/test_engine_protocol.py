"""Tests du protocole moteur Rust : coït/longueur, statuts, validation.

Nécessite rustc (compilation du binaire) ; les cas protocole purs utilisent
un faux binaire qui émet des sorties volontairement incohérentes.
"""

import os
import stat
import subprocess
import sys
import tempfile
import shutil

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import parse_spec_ir, prog_cost  # noqa: E402

import unittest  # noqa: E402
from unittest import mock  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None


def fake_engine(stdout):
    fd, path = tempfile.mkstemp(prefix="v13_fake_engine_", suffix=".sh")
    with os.fdopen(fd, "w") as f:
        f.write("#!/bin/sh\n")
        for line in stdout:
            f.write(f"echo {line!r}\n")
    os.chmod(path, os.stat(path).st_mode | stat.S_IEXEC)
    self_path = path
    return self_path


@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestRealEngine(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from engine import compile_engine
        cls.run_engine = None
        import engine
        cls.engine = engine
        engine.compile_engine()

    def test_mul_costs_5_single_instruction(self):
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("mul:0,1"), [0, 1], 2, max_cost=5, timeout=60)
        self.assertEqual(status, "FOUND")
        self.assertEqual(prog, [("mul", 0, 1, 0, 0)])
        self.assertEqual(cost, 5)
        self.assertEqual(prog_cost(prog), cost)

    def test_two_instructions_cost_2(self):
        # registres : 0=x, 1=y, 2=const 0, 3=const 1, 4=temp 1, 5=temp 2
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("add:0,1;add:4,1"), [0, 1], 2, max_cost=2, timeout=60)
        self.assertEqual(status, "FOUND")
        self.assertEqual(cost, 2)
        self.assertEqual(len(prog), 2)
        self.assertEqual(prog_cost(prog), cost)
        self.assertEqual(prog[0][0], "add")
        self.assertEqual(prog[1][0], "add")

    def test_cost_is_not_confused_with_length(self):
        # mul coûte 5 avec UNE instruction : LENGTH 1, COST 5
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("mul:0,1"), [0, 1], 2, max_cost=5, timeout=60)
        self.assertEqual(len(prog), 1)
        self.assertEqual(cost, 5)

    def test_invalid_register_is_error_not_panic(self):
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("mul:0,50"), [0, 1], 1, max_cost=5, timeout=60)
        self.assertIsNone(prog)
        self.assertIn(status, ("INVALID_SPEC", "RESOURCE_LIMIT", "ERROR"))

    def test_zero_budget_is_budget_exhausted(self):
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("xor:0,1"), [0, 1], 2, max_cost=4, node_budget=0, timeout=60)
        self.assertIsNone(prog)
        self.assertEqual(status, "BUDGET_EXHAUSTED")

    def test_tiny_budget_returns_bounded(self):
        import time
        t0 = time.time()
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("add:0,1;add:4,1"), [0, 1], 2, max_cost=4,
            node_budget=2000, timeout=60)
        self.assertLess(time.time() - t0, 60)
        self.assertIn(status, ("BUDGET_EXHAUSTED", "EXHAUSTED_NO_CANDIDATE",
                               "EXHAUSTED_WITH_HEURISTIC_DEDUP", "FOUND"))
        if prog is not None:
            self.assertEqual(prog_cost(prog), cost)

    def test_budget_and_invalid_are_distinct(self):
        _p1, _c1, s_budget = self.engine.run_engine(
            parse_spec_ir("xor:0,1"), [0, 1], 2, max_cost=4, node_budget=0, timeout=60)
        _p2, _c2, s_invalid = self.engine.run_engine(
            parse_spec_ir("mul:0,50"), [0, 1], 1, max_cost=4, timeout=60)
        self.assertEqual(s_budget, "BUDGET_EXHAUSTED")
        self.assertNotEqual(s_invalid, "BUDGET_EXHAUSTED")


class TestProtocolParsing(unittest.TestCase):
    """Cas protocole purs : faux binaire, pas de compilation requise."""

    def _run(self, stdout):
        from engine import run_engine
        fake = fake_engine(stdout)
        try:
            return run_engine(parse_spec_ir("add:0,1"), [0, 1], 1,
                              max_cost=4, engine_bin=fake, timeout=30)
        finally:
            os.remove(fake)

    def test_cost_mismatch_rejected(self):
        prog, cost, status = self._run(
            ["IR add 0 1 0", "COST 9", "LENGTH 1", "STATUS FOUND"])
        self.assertIsNone(prog)
        self.assertEqual(status, "ERROR")

    def test_length_mismatch_rejected(self):
        prog, cost, status = self._run(
            ["IR add 0 1 0", "COST 1", "LENGTH 2", "STATUS FOUND"])
        self.assertIsNone(prog)
        self.assertEqual(status, "ERROR")

    def test_coherent_output_accepted(self):
        prog, cost, status = self._run(
            ["IR add 0 1 0", "COST 1", "LENGTH 1", "STATUS FOUND"])
        self.assertEqual(status, "FOUND")
        self.assertEqual(prog, [("add", 0, 1, 0, 0)])
        self.assertEqual(cost, prog_cost(prog))

    def test_status_only_output(self):
        prog, cost, status = self._run(["STATUS BUDGET_EXHAUSTED"])
        self.assertIsNone(prog)
        self.assertEqual(status, "BUDGET_EXHAUSTED")

    def test_no_status_is_error(self):
        prog, cost, status = self._run(["garbage line"])
        self.assertIsNone(prog)
        self.assertIn(status, ("ERROR", "INVALID_SPEC"))

    def test_default_search_resources_are_bounded(self):
        import engine
        from types import SimpleNamespace

        calls = {}

        def fake_run(args, **_kwargs):
            calls["args"] = args
            return SimpleNamespace(
                returncode=0, stdout="STATUS BUDGET_EXHAUSTED\n", stderr="")

        with mock.patch("resources.resolve_resource_plan",
                        return_value={"seen_bits": 24}), \
                mock.patch.object(engine.subprocess, "run", side_effect=fake_run):
            _prog, _cost, status = engine.run_engine(
                parse_spec_ir("add:0,1"), [0, 1], 1, max_cost=2,
                engine_bin="fake-engine")

        self.assertEqual(status, "BUDGET_EXHAUSTED")
        self.assertNotIn("--threads", calls["args"])
        self.assertEqual(
            calls["args"][calls["args"].index("--seen-bits") + 1], "24")

    def test_worker_exit_without_status_is_not_invalid_spec(self):
        import engine
        from types import SimpleNamespace

        with mock.patch.object(
                engine.subprocess, "run",
                return_value=SimpleNamespace(returncode=-9, stdout="",
                                              stderr="")):
            prog, _cost, status = engine.run_engine(
                parse_spec_ir("add:0,1"), [0, 1], 1, max_cost=2,
                engine_bin="fake-engine")

        self.assertIsNone(prog)
        self.assertEqual(status, "ERROR")


if __name__ == "__main__":
    unittest.main()
