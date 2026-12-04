import OMAStatements.S_mo_217990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    unfold OMA.S_mo_217990.flux3 OMA.S_mo_217990.fluxThreeHalves
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, if_pos (mul_nonneg hx hx), Real.sqrt_mul_self hx]
    · have hneg : (0 : ℝ) ≤ -x := le_of_lt (neg_pos.mpr hx)
      have hlt : x * -x < 0 := mul_neg_of_neg_of_pos hx (neg_pos.mpr hx)
      have heq : -(x * -x) = (-x) * (-x) := by ring
      rw [abs_of_neg hx, if_neg (not_le.mpr hlt), heq, Real.sqrt_mul_self hneg]
      ring
  · intro y
    unfold OMA.S_mo_217990.flux3 OMA.S_mo_217990.fluxThreeHalves
    by_cases hy : 0 ≤ y
    · rw [if_pos hy, abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
    · have hneg : (0 : ℝ) ≤ -y := le_of_lt (neg_pos.mpr (not_le.mp hy))
      have h := Real.mul_self_sqrt hneg
      rw [if_neg hy, abs_neg, abs_of_nonneg (Real.sqrt_nonneg (-y)), neg_mul, h]
      ring
