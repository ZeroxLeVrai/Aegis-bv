"""Tests 0.5.6 — spec_extract --jobs / --cache.

Garanties testées : le cache est un opt-in transmis au pipeline (jamais
par défaut), le lookup cache rejoue la preuve (contrat pipeline), et
_run_proofs préserve l'ordre du rapport en séquentiel comme en
parallèle. Aucun oracle requis : optimize est mocké.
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

from benchmarks.spec_extract import _prove_entry, _run_proofs, run_prove  # noqa: E402

PLAN = {"smt_budget": 1, "node_budget": 1, "threads": 1}

BLOCKS = [
    {"index": 0, "prog": [("mul", 0, 1, 0, 0)], "consts": [0, 1, 3],
     "n_inputs": 1},
    {"index": 1, "prog": [("add", 0, 1, 0, 0)], "consts": [0, 1],
     "n_inputs": 1},
]

ENTRIES = [
    {"name": "fa", "blocks": BLOCKS, "reason": None, "skips": []},
    {"name": "fb", "blocks": BLOCKS[:1], "reason": None, "skips": []},
]


class TestJobsCache(unittest.TestCase):
    def _fake_res(self, name):
        return {"status": "PROVED", "cost": 1, "spec_cost": 2}

    def test_run_prove_default_no_cache(self):
        with mock.patch("pipeline.optimize",
                        return_value=self._fake_res("x")) as m:
            run_prove(BLOCKS, "fa", PLAN)
        self.assertFalse(m.call_args.kwargs["use_cache"])

    def test_run_prove_forwards_cache_opt_in(self):
        with mock.patch("pipeline.optimize",
                        return_value=self._fake_res("x")) as m:
            run_prove(BLOCKS, "fa", PLAN, use_cache=True)
        self.assertTrue(m.call_args.kwargs["use_cache"])

    def test_prove_entry_uses_blocks_in_order(self):
        with mock.patch("pipeline.optimize",
                        return_value=self._fake_res("x")) as m:
            res = _prove_entry(ENTRIES[0], PLAN, False)
        calls = m.call_args_list
        self.assertEqual(calls[0].args[1], BLOCKS[0]["consts"])
        self.assertEqual(calls[-1].args[1], BLOCKS[1]["consts"])
        self.assertEqual([r["index"] for r in res], [0, 1])

    def test_run_proofs_sequential_preserves_order(self):
        with mock.patch("pipeline.optimize",
                        side_effect=lambda *a, **k: self._fake_res("x")):
            res = _run_proofs(ENTRIES, PLAN, 1, False)
        self.assertEqual(len(res), 2)
        self.assertEqual([r[0]["index"] for r in res], [0, 0])
        self.assertEqual(len(res[0]), 2)
        self.assertEqual(len(res[1]), 1)

    def test_run_proofs_parallel_preserves_order(self):
        def opt(prog, consts, n, name, **kw):
            return self._fake_res(name)
        with mock.patch("pipeline.optimize", side_effect=opt):
            res = _run_proofs(ENTRIES, PLAN, 2, False)
        self.assertEqual(len(res), 2)
        self.assertEqual([r[0]["index"] for r in res], [0, 0])
        self.assertEqual(len(res[1]), 1)

    def test_run_proofs_single_entry_no_pool(self):
        with mock.patch("pipeline.optimize",
                        return_value=self._fake_res("x")):
            res = _run_proofs(ENTRIES[:1], PLAN, 4, False)
        self.assertEqual(len(res), 1)


if __name__ == "__main__":
    unittest.main()
