import OMAStatements.S_mse_254953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_254953.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Iio]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hc
    rw [Real.rpow_one] at this
    linarith
  · intro h
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) h
    rw [Real.rpow_one] at this
    linarith
