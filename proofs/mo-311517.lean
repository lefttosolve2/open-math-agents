import OMAStatements.S_mo_311517
import Mathlib

/-!
Proof of mo-311517. The swap condition is not needed: if `x` is an integer root of
`x² + L x + P Q = 0` then the discriminant is `(2x + L)²`, its integer square root is `|2x + L|`,
and `(|2x + L| - L) / 2` is either `x` or the other root `-x - L`.
-/

open OMA.S_mo_311517

theorem OMA.solution : type_of% @OMA.S_mo_311517.main := by
  intro a b c d e f g _ _ _ _ _ _ L P Q _ y z
  constructor
  · rintro ⟨x, hx⟩
    unfold equation at hx ⊢
    unfold candidate
    have hD : L y z ^ 2 - 4 * P y * Q z = (2 * x + L y z) * (2 * x + L y z) := by
      linear_combination (-4) * hx
    rw [hD, Int.sqrt_eq]
    rcases le_or_gt 0 (2 * x + L y z) with h | h
    · rw [Int.natAbs_of_nonneg h, show 2 * x + L y z - L y z = 2 * x by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
      exact hx
    · rw [Int.ofNat_natAbs_of_nonpos h.le,
        show -(2 * x + L y z) - L y z = 2 * (-x - L y z) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
      linear_combination hx
  · intro h
    exact ⟨_, h⟩
