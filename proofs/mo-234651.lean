import OMAStatements.S_mo_234651
import Mathlib

/-!
# Projective invariance of the twisted binary quartic action

Proves `OMA.S_mo_234651.main`: scaling the matrix entries `(p, q, r, s)` by any
nonzero scalar `k : ℝ` multiplies the homogeneous quartic argument by `k` (hence
scales the quartic by `k ^ 4`) and multiplies the squared determinant `(p * s - q * r) ^ 2`
by `k ^ 4`, leaving the quotient invariant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hdet
  have hden1 : ((k * p) * (k * s) - (k * q) * (k * r)) ^ 2 ≠ 0 := by
    have hfac : (k * p) * (k * s) - (k * q) * (k * r) = k ^ 2 * (p * s - q * r) := by ring
    rw [hfac]
    exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hk) hdet)
  have hden2 : (p * s - q * r) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  dsimp [OMA.S_mo_234651.quartic]
  rw [div_eq_div_iff hden1 hden2]
  ring
