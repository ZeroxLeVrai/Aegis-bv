import os
import shutil
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import egraph  # noqa: E402


@unittest.skipUnless(shutil.which("rustc"), "rustc absent")
class TestRustExtractServer(unittest.TestCase):
    def setUp(self):
        self.old_server = egraph._EXTRACT_SERVER_OPT_IN
        egraph._stop_extract_worker()
        self.graph = egraph.EGraph(64)
        x = self.graph.add(("var", 0))
        y = self.graph.add(("var", 1))
        add = self.graph.add(("add", x, y))
        mul = self.graph.add(("mul", x, y))
        self.root = self.graph.add(("xor", add, mul))

    def tearDown(self):
        egraph._stop_extract_worker()
        egraph._EXTRACT_SERVER_OPT_IN = self.old_server

    def test_worker_is_reused_and_matches_subprocess(self):
        egraph._EXTRACT_SERVER_OPT_IN = True
        first = egraph._run_extract_rust(self.graph, self.root, 4096)
        if first is None:
            if os.environ.get("AEGIS_RISCV_PREBUILT"):
                self.fail("prebuilt RISC-V extraction kernel failed")
            self.skipTest("kernel Rust non exécutable (fail-soft)")
        self.assertIsNotNone(egraph._EXTRACT_WORKER)
        pid = egraph._EXTRACT_WORKER[1].pid
        second = egraph._run_extract_rust(self.graph, self.root, 4096)
        self.assertEqual(egraph._EXTRACT_WORKER[1].pid, pid)
        egraph._EXTRACT_SERVER_OPT_IN = False
        subprocess_tree = egraph._run_extract_rust(self.graph, self.root, 4096)
        self.assertEqual(second, first)
        self.assertEqual(subprocess_tree, first)

    def test_worker_failure_retries_subprocess(self):
        egraph._EXTRACT_SERVER_OPT_IN = True
        with mock.patch.object(egraph, "_worker_request", return_value=None), \
                mock.patch.object(egraph.subprocess, "run",
                                  wraps=egraph.subprocess.run) as run:
            tree = egraph._run_extract_rust(self.graph, self.root, 4096)
        if tree is None:
            if os.environ.get("AEGIS_RISCV_PREBUILT"):
                self.fail("prebuilt RISC-V extraction kernel failed")
            self.skipTest("kernel Rust non exécutable (fail-soft)")
        self.assertTrue(any("input" in call.kwargs
                            for call in run.call_args_list))


if __name__ == "__main__":
    unittest.main()
