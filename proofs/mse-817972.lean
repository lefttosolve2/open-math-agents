import OMAStatements.S_mse_817972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_817972.main := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (3 / 2))
  · have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> nlinarith
  · have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> nlinarith
