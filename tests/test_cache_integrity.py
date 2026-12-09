"""Tests d'intégrité du cache : preuve liée à la paire (prog, consts, coût)."""

import copy
import os
import shutil
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import cache as cache_mod  # noqa: E402
from ir import parse_spec_ir, prog_cost, prog_to_lean  # noqa: E402
from lean_judge import build_lean  # noqa: E402

SPEC = parse_spec_ir("mul:0,4")
CAND = [("shl", 0, 2, 0, 1), ("add", 3, 0, 0, 0)]


def ok_verify(_text, _path, _n):
    return ("OK", "", 0.01)


def bad_verify(_text, _path, _n):
    return ("FAIL", "preuve invalide", 0.01)


class CacheCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="v13_cache_test_")
        os.environ["V13_CACHE"] = os.path.join(self.tmp, "verified_cache.json")
        cache_mod.clear()
        self.spec_consts = [0, 1, 3, 73]
        self.cand_consts = [0, 1, 2]
        self.n = 1
        self.lean = build_lean(
            "t", prog_to_lean(SPEC, self.spec_consts, self.n),
            prog_to_lean(CAND, self.cand_consts, self.n), self.n)
        self.fp = cache_mod.fingerprint(SPEC, self.spec_consts, self.n)
        self.entry = cache_mod.build_entry(
            "t", SPEC, self.spec_consts, CAND, self.cand_consts, self.n,
            self.lean, cost=prog_cost(CAND))
        cache_mod.store(self.fp, self.entry)

    def tearDown(self):
        cache_mod.clear()
        shutil.rmtree(self.tmp, ignore_errors=True)
        os.environ.pop("V13_CACHE", None)


class TestHappyPath(CacheCase):
    def test_valid_entry_replays(self):
        got = cache_mod.lookup(self.fp, "t", SPEC, self.spec_consts, self.n,
                               ok_verify)
        self.assertIsNotNone(got)
        self.assertEqual([tuple(p) for p in got["prog"]], CAND)
        self.assertEqual(got["cost"], prog_cost(CAND))

    def test_entry_is_self_linked(self):
        got = cache_mod.lookup(self.fp, "t", SPEC, self.spec_consts, self.n,
                               ok_verify)
        self.assertEqual(got["ir_semantics_version"],
                         cache_mod.IR_SEMANTICS_VERSION)
        self.assertEqual(got["cost_model_version"],
                         cache_mod.COST_MODEL_VERSION)
        self.assertEqual(got["proof_status"], "LEAN_OK")

    def test_verify_failure_invalidates(self):
        self.assertIsNone(cache_mod.lookup(self.fp, "t", SPEC,
                                           self.spec_consts, self.n,
                                           bad_verify))


class TestTampering(CacheCase):
    def _lookup_after(self, mutate):
        data = cache_mod._load()
        entry = copy.deepcopy(data[self.fp])
        mutate(entry)
        data[self.fp] = entry
        cache_mod._store(data)
        return cache_mod.lookup(self.fp, "t", SPEC, self.spec_consts, self.n,
                                ok_verify)

    def test_altered_cost_rejected(self):
        self.assertIsNone(self._lookup_after(
            lambda e: e.update(cost=e["cost"] + 1)))

    def test_altered_prog_rejected(self):
        def mutate(e):
            e["prog"] = [list(p) for p in e["prog"]]
            e["prog"][0][2] = 5
        self.assertIsNone(self._lookup_after(mutate))

    def test_altered_consts_rejected(self):
        self.assertIsNone(self._lookup_after(
            lambda e: e.update(consts=[0, 1, 99])))

    def test_inconsistent_lean_field_never_trusted(self):
        """Le champ `lean` stocké est ignoré : la preuve rejouée est
        reconstruite depuis (prog, consts) et comparée via lean_sha.
        Remplacer `lean` seul ne fait pas accepter une autre preuve."""
        other = [("add", 0, 2, 0, 0)]
        other_lean = build_lean(
            "t", prog_to_lean(SPEC, self.spec_consts, self.n),
            prog_to_lean(other, self.cand_consts, self.n), self.n)

        def mutate(e):
            e["lean"] = other_lean
        got = self._lookup_after(mutate)
        self.assertIsNotNone(got)
        self.assertEqual(got["lean"], self.lean)

    def test_forged_consistent_entry_rejected_by_lean_replay(self):
        """Attaque plus forte : prog + lean + lean_sha forgés COHÉRENTS.
        Seul le rejeu Lean (qui échoue sur un faux théorème) sauve."""
        import hashlib
        other = [("add", 0, 2, 0, 0)]
        forged = build_lean(
            "t", prog_to_lean(SPEC, self.spec_consts, self.n),
            prog_to_lean(other, self.cand_consts, self.n), self.n)

        def mutate(e):
            e["prog"] = [list(p) for p in other]
            e["lean"] = forged
            e["lean_sha"] = hashlib.sha256(forged.encode()).hexdigest()
        self.assertIsNone(self._lookup_after(mutate))

    def test_wrong_versions_rejected(self):
        self.assertIsNone(self._lookup_after(
            lambda e: e.update(cost_model_version="ancien")))

    def test_bogus_registers_rejected(self):
        def mutate(e):
            e["prog"] = [[ "add", 0, 99, 0, 0 ]]
        self.assertIsNone(self._lookup_after(mutate))


class TestStoreAutoVersioning(CacheCase):
    def test_raw_dict_gets_versions(self):
        raw_lean = build_lean(
            "raw", prog_to_lean(SPEC, self.spec_consts, self.n),
            prog_to_lean(CAND, self.cand_consts, self.n), self.n)
        raw = {"name": "raw", "prog": [list(p) for p in CAND],
               "consts": self.cand_consts,
               "cost": prog_cost(CAND), "lean": raw_lean,
               "n_inputs": self.n, "spec_prog": [list(p) for p in SPEC],
               "spec_consts": self.spec_consts}
        # Contrat V19 : le fp est l'empreinte de la spec reçue (plus de clé libre).
        fp = cache_mod.fingerprint(SPEC, self.spec_consts, self.n)
        cache_mod.store(fp, raw)
        got = cache_mod.lookup(fp, "raw", SPEC, self.spec_consts, self.n,
                               ok_verify)
        self.assertIsNotNone(got)
        self.assertIn("lean_sha", got)


if __name__ == "__main__":
    unittest.main()
