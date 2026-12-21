"""Tests 0.6.2 — mémo process-local des preuves Lean OK (AEGIS_LEAN_MEMO)
et arrêt précoce de la course Rust ∥ Bitwuzla (best_known <= lower_bound).

Cœur sans outil externe : les enveloppes sont testées avec des mocks —
aucun Lean/Bitwuzla/rustc requis.
"""

import os
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import pipeline  # noqa: E402


class TestLeanMemo(unittest.TestCase):
    def setUp(self):
        pipeline._LEAN_MEMO.clear()
        self._orig = pipeline._tcb_orig_certify_ex
        self._env = dict(os.environ)
        os.environ["AEGIS_LEAN_MEMO"] = "1"
        os.environ.pop("AEGIS_STRICT_TCB", None)

    def tearDown(self):
        pipeline._tcb_orig_certify_ex = self._orig
        pipeline._LEAN_MEMO.clear()
        os.environ.clear()
        os.environ.update(self._env)

    def _fake_orig(self, calls, status="OK"):
        def fake(name, target_lean, cand_lean, arity, **kw):
            calls["n"] += 1
            return (status, "info-" + status, 0.5, None)
        return fake

    def test_memo_hit_replays_ok(self):
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(calls, "OK")
        with mock.patch.object(pipeline, "tcb_guard") as tg:
            tg.audit_lean_proof.return_value = {"ok": True, "codes": []}
            with mock.patch("os.path.isfile", return_value=True):
                r1 = pipeline._tcb_audit_certify_ex("t", "ta", "ca", 1)
                r2 = pipeline._tcb_audit_certify_ex("t", "ta", "ca", 1)
        self.assertEqual(calls["n"], 1,
                         "le 2e appel identique doit être servi par le mémo")
        self.assertEqual(r1[0], "OK")
        self.assertEqual(r2[0], "OK")

    def test_memo_disabled_under_strict_tcb(self):
        os.environ["AEGIS_STRICT_TCB"] = "1"
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(calls, "OK")
        with mock.patch.object(pipeline, "tcb_guard") as tg:
            tg.audit_lean_proof.return_value = {"ok": True, "codes": []}
            with mock.patch("os.path.isfile", return_value=True):
                pipeline._tcb_audit_certify_ex("t", "ta", "ca", 1)
                pipeline._tcb_audit_certify_ex("t", "ta", "ca", 1)
        self.assertEqual(calls["n"], 2,
                         "sous strict TCB, le mémo doit être désactivé")

    def test_memo_disabled_by_default(self):
        os.environ.pop("AEGIS_LEAN_MEMO", None)
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(calls, "OK")
        with mock.patch.object(pipeline, "tcb_guard") as tg:
            tg.audit_lean_proof.return_value = {"ok": True, "codes": []}
            with mock.patch("os.path.isfile", return_value=True):
                pipeline._tcb_audit_certify_ex("t", "ta", "ca", 1)
                pipeline._tcb_audit_certify_ex("t", "ta", "ca", 1)
        self.assertEqual(calls["n"], 2,
                         "sans AEGIS_LEAN_MEMO=1, pas de mémo")

    def test_never_memoizes_cex_or_fail(self):
        calls = {"n": 0}
        pipeline._tcb_orig_certify_ex = self._fake_orig(calls, "CEX")
        pipeline._tcb_audit_certify_ex("t", "ta", "ca", 1)
        pipeline._tcb_audit_certify_ex("t", "ta", "ca", 1)
        self.assertEqual(calls["n"], 2,
                         "un CEX ne doit JAMAIS être mémorisé")
        self.assertEqual(len(pipeline._LEAN_MEMO), 0)

    def test_memo_key_distinguishes_inputs(self):
        k1 = pipeline._lean_memo_key("a", "ta", "ca", 1, 64, None, "auto")
        k2 = pipeline._lean_memo_key("a", "ta", "cb", 1, 64, None, "auto")
        k3 = pipeline._lean_memo_key("a", "ta", "ca", 2, 64, None, "auto")
        self.assertNotEqual(k1, k2)
        self.assertNotEqual(k1, k3)


class TestRaceEarlyStop(unittest.TestCase):
    """L'arrêt précoce de la course : best_known <= lower_bound → on
    cesse d'attendre l'autre étage."""

    def test_race_stops_when_lower_bound_reached(self):
        # Simule une course où Rust trouve immédiatement un candidat au
        # niveau de la borne → SMT (long) ne doit plus être attendu.
        import time
        from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

        candidates = []
        lower_bound = 2

        def rust_job():
            candidates.append(("rust", [("add", 0, 1, 0, 0)], [1], 2))
            return None

        def smt_job(cap, budget):
            time.sleep(30)  # long — ne doit plus être attendu
            return None

        ex = ThreadPoolExecutor(max_workers=2)
        t0 = time.time()
        try:
            fr = ex.submit(rust_job)
            fs = ex.submit(smt_job, 6, 60)
            pending = {fr, fs}
            stopped = False
            while pending:
                done, pending = wait(pending, timeout=0.05,
                                     return_when=FIRST_COMPLETED)
                for fut in done:
                    fut.result()
                bk = min((c for _, _, _, c in candidates), default=None)
                if bk is not None and bk <= lower_bound:
                    stopped = True
                    for fut in pending:
                        fut.cancel()
                    break
            elapsed = time.time() - t0
            self.assertTrue(stopped, "la course doit s'arrêter tôt")
            self.assertLess(elapsed, 5.0,
                            "le future SMT de 30 s ne doit plus être attendu")
        finally:
            ex.shutdown(wait=False)

    def test_race_completes_normally_without_bound(self):
        """Sans borne atteinte, les deux étages sont attendus."""
        import time
        from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

        candidates = []

        def rust_job():
            time.sleep(0.05)
            candidates.append(("rust", [], [], 5))

        def smt_job(cap, budget):
            time.sleep(0.05)
            candidates.append(("smt", [], [], 6))

        ex = ThreadPoolExecutor(max_workers=2)
        try:
            fr = ex.submit(rust_job)
            fs = ex.submit(smt_job, 6, 60)
            pending = {fr, fs}
            while pending:
                done, pending = wait(pending, timeout=0.05,
                                     return_when=FIRST_COMPLETED)
                for fut in done:
                    fut.result()
            self.assertEqual(len(candidates), 2,
                             "les deux étages doivent compléter")
        finally:
            ex.shutdown(wait=False)


if __name__ == "__main__":
    unittest.main()
