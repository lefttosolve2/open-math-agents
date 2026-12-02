import OMAStatements.S_mse_3778987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3778987.main := by
  refine ⟨0, ?_⟩
  refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < (n : ℝ) ^ 2 + 5 by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg ((n : ℝ) - 1)])
