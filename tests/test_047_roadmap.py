"""Tests 0.4.7 — preuves polymorphes universelles, Constant-Time certifié,
Proof-Carrying Code.

1. Polymorphe ∀ (w : Nat) : modes bit-à-bit (commutativité — preuve Lean en
   CI —, associativité, De Morgan : formes générées) et arithmétique (ring),
   garde `(hw : w ≥ 1)`, escalade honnête de certify_polymorphic_ex ;
   largeur non standard w = 37 (bv_decide, CI) ; émission générique
   `width_sym` (compat byte-à-byte sans l'option).
2. Constant-Time : modèle de fuite {udiv, urem, select}, certificat Lean à
   deux théorèmes (CI), force_branchless (différentiel, multi-select,
   préfixe non vide), pipeline --certify-ct (rejet fail-closed d'une spec
   udiv SANS Lean requis ; PROVED mocké avec certificat ; refus si le
   certificat échoue).
3. PCC : émission d'un pack (--statut non prouvé refusé), vérification
   (digest, rejeu Lean en CI), altération détectée (digest_mismatch, sans
   Lean requis).

Fail-closed partout : sans Lean, les tests de preuve sont SKIPPÉS —
jamais un faux OK.
"""

import json
import os
import sys
import random
import shutil
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import aegis_bv  # noqa: E402
import branchless  # noqa: E402
import constant_time  # noqa: E402
import ir as ir_mod  # noqa: E402
import lean_judge  # noqa: E402
import pcc_bundle  # noqa: E402
import pipeline as pipeline_mod  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None

M = (1 << 64) - 1


def _eval_ir(prog, consts, n_inputs, vals):
    """Mini-évaluateur IR indépendant (sémantique enveloppée)."""
    out = []
    base = n_inputs + len(consts)

    def rd(r):
        if r < base:
            return ([vals.get(i, 0) for i in range(n_inputs)]
                    + list(consts))[r]
        return out[r - base]

    for inst in prog:
        op, a, b = inst[0], rd(inst[1]), rd(inst[2])
        c = rd(inst[3]) if op == "select" else 0
        if op == "icmpult":
            r = 1 if a < b else 0
        elif op == "icmpslt":
            r = 1 if (a >> 63) > (b >> 63) else 0
        elif op == "icmpeq":
            r = 1 if a == b else 0
        elif op == "sub":
            r = (a - b) & M
        elif op == "add":
            r = (a + b) & M
        elif op == "xor":
            r = a ^ b
        elif op == "and":
            r = a & b
        elif op == "or":
            r = a | b
        elif op == "select":
            r = b if a != 0 else c
        else:
            raise ValueError(op)
        out.append(r & M)
    return out[-1]


class TestVersion047(unittest.TestCase):
    def test_version_bumped(self):
        self.assertEqual(aegis_bv.__version__, "0.4.7")
        with open(os.path.join(ROOT, "pyproject.toml"), encoding="utf-8") as f:
            self.assertIn('version = "0.4.7"', f.read())


class TestPolymorphic(unittest.TestCase):
    """Phase 1 — preuves polymorphes universelles ∀ (w : Nat)."""

    def test_generic_signature_has_guard(self):
        code = lean_judge.build_polymorphic_lean(
            "t047", "(x ^^^ y)", "(y ^^^ x)", 2, mode="bitwise")
        self.assertIn("(w : Nat)", code)
        self.assertIn("(hw : w ≥ 1)", code)
        self.assertIn("BitVec w", code)

    def test_bitwise_modes_emit_ordered_simp(self):
        code = lean_judge.build_polymorphic_lean(
            "t047c", "(x ^^^ y)", "(y ^^^ x)", 2, mode="bitwise")
        self.assertIn("BitVec.xor_comm", code)
        code_ac = lean_judge.build_polymorphic_lean(
            "t047ac", "((x ^^^ y) ^^^ z)", "(x ^^^ (y ^^^ z))", 3,
            mode="bitwise_ac")
        self.assertIn("BitVec.xor_assoc", code_ac)
        code_dm = lean_judge.build_polymorphic_lean(
            "t047dm", "(~~~(x &&& y))", "(~~~x ||| ~~~y)", 2,
            mode="bitwise_dm")
        self.assertIn("BitVec.not_and", code_dm)
        self.assertIn("BitVec.not_or", code_dm)

    def test_ring_mode_unchanged_shape(self):
        code = lean_judge.build_polymorphic_lean(
            "t047r", "(x * 315)", "(x * 315)", 1, mode="ring")
        self.assertIn("BitVec.eq_of_toNat_eq", code)
        self.assertIn("omega", code)
        self.assertIn("(hw : w ≥ 1)", code)

    def test_ladder_order_honest(self):
        """Escalade : ring → bitwise → bitwise_ac → bitwise_dm → bv_decide ;
        chaque mode est un run Lean indépendant (aucun OK sans Lean)."""
        calls = []

        def fake_run(code, path, arity, timeout=180):
            calls.append(code)
            return ("FAIL", "no lean in test", 0.0)

        with mock.patch.object(lean_judge, "run_lean", side_effect=fake_run):
            st, _info, mode = lean_judge.certify_polymorphic_ex(
                "t047lad", "(x ^^^ y)", "(y ^^^ x)", 2, path="/tmp/t047.lean")
        self.assertEqual(st, "FAIL")
        self.assertEqual(mode, "bv")
        self.assertEqual(len(calls), 5)
        self.assertIn("omega", calls[0])
        self.assertIn("BitVec.xor_comm", calls[1])
        self.assertIn("BitVec.xor_assoc", calls[2])
        self.assertIn("BitVec.not_and", calls[3])
        self.assertIn("bv_decide", calls[4])

    def test_width_sym_generic_emission(self):
        prog = [("add", 0, 2, 0, 0), ("xor", 1, 3, 0, 0)]
        fixed = ir_mod.prog_to_lean(prog, [5], 2)
        self.assertIn("(5 : BitVec 64)", fixed)
        self.assertNotIn("BitVec w", fixed)
        gen = ir_mod.prog_to_lean(prog, [5], 2, width_sym="w")
        self.assertIn("(5 : BitVec w)", gen)
        self.assertNotIn("BitVec 64", gen)

    def test_width_sym_byte_compat(self):
        """Sans width_sym : sortie BYTE-IDENTIQUE (compat lean_sha caches)."""
        progs = [
            ([("ashr", 0, 1, 0, 0)], [63], 1),
            ([("rotl", 0, 1, 0, 0)], [7], 1),
            ([("icmpslt", 0, 1, 0, 0), ("select", 2, 0, 1, 0)], [], 2),
            ([("mulhu", 0, 1, 0, 0)], [], 2),
        ]
        for prog, consts, n in progs:
            a = ir_mod.prog_to_lean(prog, consts, n)
            b = ir_mod.prog_to_lean(prog, consts, n, width_sym=None)
            self.assertEqual(a, b)

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_polymorphic_bitwise_comm_ok(self):
        """Identité bit-à-bit universelle prouvée SANS fixer w.

        Chaque mode bitwise est joué directement contre run_lean : en cas
        d'échec, le message embarque la stderr Lean BRUTE par mode
        (diagnostic exact des noms de lemmes / tactiques, cf. test 046)."""
        results = {}
        for mode in ("bitwise", "bitwise_ac", "bitwise_dm"):
            code = lean_judge.build_polymorphic_lean(
                "t047_xor_comm", "(y ^^^ x)", "(x ^^^ y)", 2, mode=mode)
            st, info, _dt = lean_judge.run_lean(
                code, os.path.join(tempfile.gettempdir(),
                                   f"t047_xor_comm_{mode}.lean"), 2, timeout=90)
            results[mode] = [st, str(info)[-600:]]
            if st == "OK":
                break
        self.assertTrue(any(r[0] == "OK" for r in results.values()),
                        json.dumps(results))

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_fixed_width_37_bitwise_and_arith(self):
        """Largeur NON STANDARD w = 37 : bv_decide tranche (bit-à-bit et
        arithmétique enveloppée)."""
        for name, targ, cand in (
                ("t047_w37_xor", "(x ^^^ y)", "(y ^^^ x)"),
                ("t047_w37_add", "(x + y) - y", "x")):
            st, info, _dt, _mode = lean_judge.certify_ex(
                name, targ, cand, 2, width=37,
                path=os.path.join(tempfile.gettempdir(), name + ".lean"))
            self.assertEqual(st, "OK", f"{name}: {str(info)[:400]}")

    def test_parametric_rule_recorded(self):
        """Promotion automatique : OK polymorphe → PARAMETRIC_LEAN_OK
        (spécification mul×7 : un vrai candidat constmul est prouvé, le
        test reste mécanique sans Lean)."""
        recorded = {}

        def fake_record(name, sp, sc, cp, cc, n, lean, width=64, widths=None,
                        proof_scope=None):
            recorded[proof_scope] = list(widths or [])

        with mock.patch.object(pipeline_mod, "engine") as eng, \
                mock.patch.object(pipeline_mod, "certify_ex",
                                  return_value=("OK", "ok", 0.0, None)), \
                mock.patch.object(pipeline_mod, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline_mod, "record_rule",
                                  side_effect=fake_record), \
                mock.patch("lean_judge.certify_polymorphic_ex",
                           return_value=("OK", "ok", "bitwise")), \
                mock.patch.dict(os.environ, {"AEGIS_POLY_BUDGET": "0.4"}):
            eng.run_engine.return_value = (None, 0, "TIMEOUT")
            eng.compile_engine = lambda: None
            res = pipeline_mod.optimize(
                [("mul", 0, 3, 0, 0)], [0, 1, 7], 1, name="t047_poly",
                use_cache=False, verbose=False, lean="inline")
        self.assertEqual(res["status"], "PROVED", res.get("diagnosis"))
        self.assertIn("PARAMETRIC_LEAN_OK", recorded)
        self.assertEqual(recorded["PARAMETRIC_LEAN_OK"],
                         list(lean_judge.PROOF_WIDTHS))

    def test_poly_gate_skips_non_generic(self):
        """Constantes hors portée générique (≥ 256) : aucun appel poly."""
        with mock.patch.object(pipeline_mod, "engine") as eng, \
                mock.patch.object(pipeline_mod, "certify_ex",
                                  return_value=("OK", "ok", 0.0, None)), \
                mock.patch.object(pipeline_mod, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline_mod, "record_rule"), \
                mock.patch("lean_judge.certify_polymorphic_ex") as poly:
            eng.run_engine.return_value = (None, 0, "TIMEOUT")
            eng.compile_engine = lambda: None
            pipeline_mod.optimize([("xor", 0, 1, 0, 0)], [0, 1, 300], 2,
                                  name="t047_nopoly", use_cache=False,
                                  verbose=False, lean="inline")
        poly.assert_not_called()


class TestConstantTime(unittest.TestCase):
    """Phase 2 — synthèse Constant-Time certifiée (non-interférence)."""

    def test_leak_model(self):
        self.assertEqual(constant_time.VARIABLE_TIME_OPS,
                         ("udiv", "urem", "select"))
        prog = [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)]
        self.assertEqual(constant_time.ct_leaks(prog), [(1, "select")])
        self.assertFalse(constant_time.ct_safe(prog))
        self.assertEqual(constant_time.ct_opcodes(prog), [0, 3])
        self.assertTrue(constant_time.ct_safe(
            [("icmpult", 0, 1, 0, 0), ("sub", 2, 3, 0, 0)]))

    def test_ct_certificate_shape(self):
        code = constant_time.build_ct_certificate_lean(
            "t047ct", "(if x < y then (1 : BitVec 64) else (0 : BitVec 64))",
            "((0 : BitVec 64) - (if x < y then (1 : BitVec 64) "
            "else (0 : BitVec 64)))", 2, width=64,
            cand_prog=[("icmpult", 0, 1, 0, 0), ("sub", 2, 3, 0, 0)],
            secret_inputs=[0])
        self.assertIn("def t047ct_ct_vt (o : Nat) : Bool :=", code)
        self.assertIn("t047ct_ct_ops : List Nat := [0, 0]", code)
        self.assertIn("theorem t047ct_ct_structural : t047ct_ct_safe = true "
                      ":= by rfl", code)
        self.assertIn("theorem t047ct_ct_func", code)
        self.assertIn("bv_decide", code)
        self.assertIn("#print axioms t047ct_ct_structural", code)
        self.assertIn("#print axioms t047ct_ct_func", code)
        self.assertNotIn("sorryAx", code)
        self.assertNotIn("uses 'sorry'", code)

    def test_ct_refuses_leaking_candidate_before_lean(self):
        """Fail-closed : un candidat qui fuite est refusé SANS appel Lean."""
        st, info, _dt = constant_time.certify_ct(
            "t047leak", "x", "x", 1, cand_prog=[("udiv", 0, 1, 0, 0)],
            path=os.path.join(tempfile.gettempdir(), "t047leak.lean"))
        self.assertEqual(st, "FAIL")
        self.assertIn("udiv", str(info))

    def test_force_branchless_simple(self):
        out = branchless.force_branchless(
            [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)], [], 2)
        self.assertIsNotNone(out)
        prog2, consts2 = out
        self.assertFalse(any(i[0] == "select" for i in prog2))
        rng = random.Random(11)
        for _ in range(300):
            x, y = rng.getrandbits(64), rng.getrandbits(64)
            spec = x if x < y else y
            self.assertEqual(_eval_ir(prog2, consts2, 2, {0: x, 1: y}), spec)

    def test_force_branchless_general_prefix(self):
        """Préfixe non vide + milieu lisant l'icmp (0.4.7 : réécriture
        généralisée, renumérotation des temporaires)."""
        prog = [("icmpult", 0, 1, 0, 0), ("xor", 2, 0, 0, 0),
                ("select", 2, 3, 1, 0)]
        out = branchless.rewrite_suffix(prog, [], 2)
        self.assertIsNotNone(out)
        prog2, consts2 = out
        ir_mod.validate_regs(prog2, consts2, 2)
        rng = random.Random(13)
        for _ in range(500):
            x, y = rng.getrandbits(64), rng.getrandbits(64)
            icmp = 1 if x < y else 0
            spec = ((icmp ^ x) if icmp != 0 else y) & M
            self.assertEqual(_eval_ir(prog2, consts2, 2, {0: x, 1: y}), spec)

    def test_force_branchless_resists_unknown_condition(self):
        """Condition select non dérivable d'un icmp direct → None
        (fail-soft ; la stratégie CT refusera le statut)."""
        prog = [("icmpult", 0, 1, 0, 0), ("xor", 2, 0, 0, 0),
                ("select", 3, 2, 1, 0)]
        self.assertIsNone(branchless.force_branchless(prog, [], 2))

    def test_pipeline_ct_rejects_udiv_without_lean(self):
        """--certify-ct + spec udiv → FAILED (aucun Lean requis :
        la division est une fuite structurelle non éliminable)."""
        res = pipeline_mod.optimize([("udiv", 0, 1, 0, 0)], [0, 7], 2,
                                    name="t047ct_udiv", use_cache=False,
                                    verbose=False, lean="defer",
                                    certify_ct=True)
        self.assertEqual(res["status"], "FAILED")

    def test_pipeline_ct_rejects_bad_secret_input(self):
        res = pipeline_mod.optimize([("add", 0, 1, 0, 0)], [], 2,
                                    name="t047ct_si", use_cache=False,
                                    verbose=False, lean="defer",
                                    certify_ct=True, secret_inputs=[5])
        self.assertEqual(res["status"], "FAILED")

    def test_pipeline_ct_proved_with_certificate(self):
        """select-spec → étage ct_branchless → PROVED + rapport CT."""
        with mock.patch.object(pipeline_mod, "certify_ex",
                               return_value=("OK", "ok", 0.0, None)), \
                mock.patch.object(pipeline_mod, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline_mod, "engine") as eng, \
                mock.patch("constant_time.certify_ct",
                           return_value=("OK", "axok", 0.01)):
            eng.run_engine.return_value = (None, 0, "TIMEOUT")
            eng.compile_engine = lambda: None
            res = pipeline_mod.optimize(
                [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)], [], 2,
                name="t047ct_ok", use_cache=False, verbose=False,
                lean="inline", certify_ct=True, secret_inputs=[0])
        self.assertEqual(res["status"], "PROVED", res.get("diagnosis"))
        self.assertEqual(res["stage"], "ct_branchless")
        self.assertEqual(res["ct"]["status"], "OK")
        self.assertEqual(res["ct"]["secret_inputs"], [0])
        self.assertNotIn(3, res["ct"]["ops"])

    def test_pipeline_ct_refuses_when_certificate_fails(self):
        """Certificat Lean CT en échec → PROVED refusé (fail-closed)."""
        with mock.patch.object(pipeline_mod, "certify_ex",
                               return_value=("OK", "ok", 0.0, None)), \
                mock.patch.object(pipeline_mod, "verify_candidate",
                                  return_value=(True, None)), \
                mock.patch.object(pipeline_mod, "engine") as eng, \
                mock.patch("constant_time.certify_ct",
                           return_value=("FAIL", "boom", 0.01)):
            eng.run_engine.return_value = (None, 0, "TIMEOUT")
            eng.compile_engine = lambda: None
            res = pipeline_mod.optimize(
                [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)], [], 2,
                name="t047ct_ko", use_cache=False, verbose=False,
                lean="inline", certify_ct=True)
        self.assertEqual(res["status"], "FAILED")

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_ct_certificate_proved_by_lean(self):
        """Certificat CT complet prouvé par Lean : umin branchless."""
        t = branchless.get_template("umin64", 64)
        targ = ir_mod.spec_to_lean(t["spec"], t["spec_consts"],
                                   t["n_inputs"], None, 64)
        cand = ir_mod.prog_to_lean(t["cand"], t["cand_consts"],
                                   t["n_inputs"], None, 64)
        st, info, _dt = constant_time.certify_ct(
            "t047ct_umin", targ, cand, t["n_inputs"], width=64,
            cand_prog=t["cand"], secret_inputs=[0, 1],
            path=os.path.join(tempfile.gettempdir(), "t047ct_umin.lean"))
        self.assertEqual(st, "OK", str(info)[:800])


class TestPccBundle(unittest.TestCase):
    """Phase 3 — Proof-Carrying Code : émission, vérification, altération."""

    LEAN_SRC = (
        "def t047pcc_targ (x : BitVec 64) : BitVec 64 := x + 1\n"
        "def t047pcc_cand (x : BitVec 64) : BitVec 64 := x + 1\n"
        "theorem t047pcc_eq (x : BitVec 64) : "
        "t047pcc_cand x = t047pcc_targ x := by\n"
        "  simp only [t047pcc_cand, t047pcc_targ] <;> bv_decide\n"
        "\n#print axioms t047pcc_eq\n")

    def _emit(self, path):
        return pcc_bundle.emit_pcc_bundle(
            path, name="t047pcc", status="PROVED", width=64, n_inputs=1,
            spec_prog=[("add", 0, 2, 0, 0)], spec_consts=[1],
            cand_prog=[("add", 0, 2, 0, 0)], cand_consts=[1],
            lean_source=self.LEAN_SRC, proof_mode=None, poly_proof=None,
            ct_report={"status": "OK", "ops": [0], "secret_inputs": [0],
                       "seconds": 0.01},
            secret_inputs=[0], code_c="unsigned long t047pcc(unsigned long x)"
                                      "{return x + 1;}",
            code_rust=None, cost=2, spec_cost=2, seconds=1.0)

    def test_emit_refuses_unproved_status(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            with self.assertRaises(ValueError):
                pcc_bundle.emit_pcc_bundle(
                    p, name="t047pcc", status="CANDIDATE", width=64,
                    n_inputs=1, spec_prog=[], spec_consts=[], cand_prog=[],
                    cand_consts=[], lean_source=self.LEAN_SRC)
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_emit_refuses_missing_theorem(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            with self.assertRaises(ValueError):
                pcc_bundle.emit_pcc_bundle(
                    p, name="t047pcc", status="PROVED", width=64,
                    n_inputs=1, spec_prog=[], spec_consts=[], cand_prog=[],
                    cand_consts=[], lean_source="-- pas de théorème")
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_emit_structure_and_digest(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            bundle = self._emit(p)
            self.assertEqual(bundle["format"], "aegis-pcc")
            self.assertEqual(bundle["aegis_version"], "0.4.7")
            payload = bundle["payload"]
            self.assertEqual(payload["theorem"]["names"], ["t047pcc_eq"])
            self.assertEqual(payload["ct"]["status"], "OK")
            digest = bundle["integrity"]["digest"]
            self.assertEqual(len(digest), 64)
            self.assertEqual(pcc_bundle._digest(payload), digest)
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_verify_tampering_detected(self):
        """Altération d'UN champ du payload → digest_mismatch (sans Lean)."""
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            self._emit(p)
            with open(p, encoding="utf-8") as f:
                bundle = json.load(f)
            bundle["payload"]["optimized"]["cost"] = 1
            with open(p, "w", encoding="utf-8") as f:
                json.dump(bundle, f)
            rep = pcc_bundle.verify_pcc_bundle(p, replay_lean=False)
            self.assertFalse(rep["ok"])
            self.assertEqual(rep["codes"], ["digest_mismatch"])
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_verify_bad_format(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            with open(p, "w", encoding="utf-8") as f:
                f.write("{}")
            rep = pcc_bundle.verify_pcc_bundle(p, replay_lean=False)
            self.assertFalse(rep["ok"])
            self.assertEqual(rep["codes"], ["format"])
        finally:
            if os.path.exists(p):
                os.remove(p)

    def test_verify_without_lean_never_ok(self):
        """Fail-closed : sans rejeu Lean effectif, un pack n'est JAMAIS ok."""
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            self._emit(p)
            rep = pcc_bundle.verify_pcc_bundle(p, replay_lean=False)
            self.assertFalse(rep["ok"])
            self.assertIn("lean_no_run", rep["codes"])
            if not HAVE_LEAN:
                rep2 = pcc_bundle.verify_pcc_bundle(p)
                self.assertFalse(rep2["ok"])
        finally:
            if os.path.exists(p):
                os.remove(p)

    @unittest.skipUnless(HAVE_LEAN, "lean requis (validé en CI)")
    def test_verify_full_replay_ok(self):
        fd, p = tempfile.mkstemp(suffix=".json")
        os.close(fd)
        try:
            self._emit(p)
            rep = pcc_bundle.verify_pcc_bundle(p)
            self.assertTrue(rep["ok"], rep)
            self.assertEqual(rep["codes"], [])
        finally:
            if os.path.exists(p):
                os.remove(p)


if __name__ == "__main__":
    unittest.main()
