import OMAStatements.S_mse_1358037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1358037.main := by
  have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hs
  rw [← one_div_pow]
  exact sq_le_sq.mpr Real.abs_sin_le_abs
