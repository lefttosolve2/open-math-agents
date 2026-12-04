import OMAStatements.S_mo_233902
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  refine ⟨?_, fun hvw => ?_, fun hwv => ?_⟩
  · have h1 := le_abs_self (t - x)
    have h2 := neg_le_abs (t - y)
    have a1 := abs_nonneg (t - x)
    have a2 := abs_nonneg (t - y)
    have hm : 0 ≤ min w v := le_min hw hv
    have h3 : y - x ≤ |t - x| + |t - y| := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hm
    have h5 := mul_le_mul_of_nonneg_right (min_le_left w v) a1
    have h6 := mul_le_mul_of_nonneg_right (min_le_right w v) a2
    nlinarith [h4, h5, h6]
  · rw [min_eq_right hvw, sub_self, abs_zero, mul_zero, zero_add, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
  · rw [min_eq_left hwv, sub_self, abs_zero, mul_zero, add_zero,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
