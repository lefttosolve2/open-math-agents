import OMAStatements.S_mse_1154189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1154189.main := by
  intro n x h0 h1
  have key : ∀ m : ℕ, (1 - x) ^ m * (1 + (m : ℝ) * x) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have h2 : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
      have e : (1 - x) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * x) = (1 - x) ^ k * (1 + (k : ℝ) * x) - (1 - x) ^ k * (((k : ℝ) + 1) * x ^ 2) := by
        push_cast
        ring
      rw [e]
      have h3 : 0 ≤ (1 - x) ^ k * (((k : ℝ) + 1) * x ^ 2) := mul_nonneg h2 (by positivity)
      linarith
  have hk := key n
  have h2 : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
  have e : (n : ℝ) * x * (1 - x) ^ n = (1 - x) ^ n * (1 + (n : ℝ) * x) - (1 - x) ^ n := by ring
  rw [e]
  rcases eq_or_lt_of_le h2 with h | h
  · rw [← h]
    norm_num
  · linarith
