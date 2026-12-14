"""Diagnostic temporaire (P0 constdiv : deep recursion kernel du théorème
principal, run 49416760027).

Hypothèse : la chaîne `simp only` de transfert toNat sur le terme mulhu
imbriqué produit un terme de preuve trop profond pour le kernel — les
aux-théorèmes (sans simp) passent tous, div_2 est fermé par les `rw`
avant le omega final, et le omega final (contexte minimal, sonde T1
CI 49413889011 : OK) est petit.

- pa  : le script simp + omega STANDALONE sur le corps inliné (isole la
  chaîne simp du contexte du théorème principal) ;
- pd5 : endgame par `rw` ciblés SANS simp (urem d=5) — transfert toNat
  lemma par lemma, littéraux réduits par `rfl`, faits réécrits, omega
  final = sonde T1 ;
- pd7 : idem pour udiv d=7 (schéma increment avec sub).

Si pd5/pd7 passent, l'endgame constdiv devient le transfert rw ciblé.
Supprimé après diagnostic.
"""

import os
import shutil
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lean_judge import run_lean  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None

W = 18446744073709551616

PA = f"""set_option linter.unusedVariables false
theorem pa (x : BitVec 64) (hlt : x.toNat < 2 ^ 64)
    (hdm : 5 * (x.toNat / 5) + x.toNat % 5 = x.toNat) :
    (x + ((BitVec.ofNat 64 (x.toNat * 14757395258967641293 / {W})) >>> 2) *
      BitVec.ofNat 64 {W - 5}).toNat =
    (x % BitVec.ofNat 64 5).toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_umod]
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod]
  omega
#print axioms pa
"""

PD5 = f"""set_option linter.unusedVariables false
theorem pd5 (x : BitVec 64) (hlt : x.toNat < 2 ^ 64) :
    (x + ((BitVec.ofNat 64 (x.toNat * 14757395258967641293 / {W})) >>> 2) *
      BitVec.ofNat 64 {W - 5}).toNat =
    (x % BitVec.ofNat 64 5).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have hW : (2 : Nat) ^ 64 = {W} := by rfl
  have h4 : (2 : Nat) ^ 2 = 4 := by rfl
  have h5 : (5 : Nat) % 2 ^ 64 = 5 := by rfl
  have hC : {W - 5} % 2 ^ 64 = {W - 5} := by rfl
  rw [h4, h5, hC, hW]
  have hst0 : (x.toNat * 14757395258967641293 / {W}) % {W} =
      x.toNat * 14757395258967641293 / {W} := by omega
  rw [hst0]
  have hQ : (x.toNat * 14757395258967641293 / {W}) / 4 = x.toNat / 5
    := by omega
  rw [hQ]
  have hdm : 5 * (x.toNat / 5) + x.toNat % 5 = x.toNat :=
    Nat.div_add_mod x.toNat 5
  omega
#print axioms pd5
"""

PD7 = f"""set_option linter.unusedVariables false
theorem pd7 (x : BitVec 64) (hlt : x.toNat < 2 ^ 64) :
    ((BitVec.ofNat 64 (x.toNat * 2635249153387078803 / {W}) +
        ((x - BitVec.ofNat 64 (x.toNat * 2635249153387078803 / {W})) >>>
          1)) >>> 2).toNat =
    (x / BitVec.ofNat 64 7).toNat := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  have hW : (2 : Nat) ^ 64 = {W} := by rfl
  have h2 : (2 : Nat) ^ 1 = 2 := by rfl
  have h4 : (2 : Nat) ^ 2 = 4 := by rfl
  have h7 : (7 : Nat) % 2 ^ 64 = 7 := by rfl
  rw [h2, h4, h7, hW]
  have hst0 : (x.toNat * 2635249153387078803 / {W}) % {W} =
      x.toNat * 2635249153387078803 / {W} := by omega
  rw [hst0]
  have hst2 : ({W} - x.toNat * 2635249153387078803 / {W} + x.toNat) % {W}
      = x.toNat - x.toNat * 2635249153387078803 / {W} := by omega
  rw [hst2]
  have hst3 : (x.toNat * 2635249153387078803 / {W} +
      (x.toNat - x.toNat * 2635249153387078803 / {W}) / 2) % {W} =
      x.toNat * 2635249153387078803 / {W} +
      (x.toNat - x.toNat * 2635249153387078803 / {W}) / 2 := by omega
  rw [hst3]
  have hQ : (x.toNat * 2635249153387078803 / {W} +
      (x.toNat - x.toNat * 2635249153387078803 / {W}) / 2) / 4 =
      x.toNat / 7 := by omega
  rw [hQ]
#print axioms pd7
"""


@unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
class TestDiagTransfer(unittest.TestCase):
    def _check(self, code, path, tag):
        st, info, _dt = run_lean(code, path, 1, timeout=120)
        self.assertEqual(st, "OK", msg=f"{tag}={st} : {str(info)[:2000]}")

    def test_pa_simp_standalone(self):
        self._check(PA, "aegis_diag_pa.lean", "pa")

    def test_pd5_rw_endgame(self):
        self._check(PD5, "aegis_diag_pd5.lean", "pd5")

    def test_pd7_rw_endgame(self):
        self._check(PD7, "aegis_diag_pd7.lean", "pd7")


if __name__ == "__main__":
    unittest.main()
