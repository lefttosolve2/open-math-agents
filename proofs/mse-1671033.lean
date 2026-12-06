import OMAStatements.S_mse_1671033
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1671033.main := by
  have hg : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.of_norm_bounded hg (fun n => ?_)
  rw [Real.norm_eq_abs]
  have h := Real.abs_sin_le_abs (x := 1 / ((n : ℝ) + 1) ^ 2)
  rwa [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2)] at h
