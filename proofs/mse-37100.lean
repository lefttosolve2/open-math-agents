import OMAStatements.S_mse_37100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_37100.main := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (1 : ℚ) / ((i : ℚ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℚ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      have h2 : (1 : ℚ) / (((n + 1 : ℕ) : ℚ) + 1) ^ 2 ≤ 1 / ((n : ℚ) + 1) - 1 / (((n + 1 : ℕ) : ℚ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hn hn, hn]
      linarith
  intro n
  have := key n
  have : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
  linarith
