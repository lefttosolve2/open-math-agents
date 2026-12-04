import OMAStatements.S_mse_1569298
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1569298.main := by
  have hle : ∀ n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + ((n : ℝ) + 1)) ≤ 1 / 2 / 2 ^ n := by
    intro n
    rw [div_div, show (2 : ℝ) * 2 ^ n = 2 ^ (n + 1) by ring]
    apply one_div_le_one_div_of_le (by positivity)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hf : Summable (fun n : ℕ => 1 / ((2 : ℝ) ^ (n + 1) + ((n : ℝ) + 1))) := Summable.of_nonneg_of_le (fun n => by positivity) hle (summable_geometric_two' 1)
  calc ∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + ((n : ℝ) + 1)) ≤ ∑' n : ℕ, (1 : ℝ) / 2 / 2 ^ n := Summable.tsum_le_tsum hle hf (summable_geometric_two' 1)
    _ = 1 := tsum_geometric_two' 1
