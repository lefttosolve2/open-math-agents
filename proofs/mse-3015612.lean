import OMAStatements.S_mse_3015612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3015612.main := by
  refine squeeze_zero (fun n => ?_) (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  · positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by linarith) (by nlinarith [sq_nonneg (n : ℝ)])
