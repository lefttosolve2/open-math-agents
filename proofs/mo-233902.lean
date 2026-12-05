import OMAStatements.S_mo_233902
import Mathlib

open OMA.S_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  have hm1 := min_le_left w v
  have hm2 := min_le_right w v
  have hm0 : 0 ≤ min w v := le_min hw hv
  refine ⟨?_, fun hvw => ?_, fun hwv => ?_⟩
  · have a1 : 0 ≤ |t - x| := abs_nonneg _
    have a2 : 0 ≤ |t - y| := abs_nonneg _
    have b1 := le_abs_self (t - x)
    have b2 := neg_abs_le (t - y)
    have tri : y - x ≤ |t - x| + |t - y| := by linarith
    nlinarith [mul_le_mul_of_nonneg_left tri hm0, mul_le_mul_of_nonneg_right hm1 a1,
      mul_le_mul_of_nonneg_right hm2 a2]
  · rw [min_eq_right hvw, sub_self, abs_zero, abs_of_nonpos (sub_nonpos.2 hxy)]; ring
  · rw [min_eq_left hwv, sub_self, abs_zero, abs_of_nonneg (sub_nonneg.2 hxy)]; ring
