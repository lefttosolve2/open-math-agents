import OMAStatements.S_mse_1011055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1011055.main := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · apply Real.log_nonneg
    have : 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    linarith
  · have hpos : 0 < 1 + 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
