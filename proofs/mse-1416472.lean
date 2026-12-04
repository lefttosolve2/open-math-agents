import OMAStatements.S_mse_1416472
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1416472.main := by
  intro n hn
  have h1 : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k : ℚ) ^ 2 = ((m : ℚ) - 1) * m * (2 * m - 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have h2 : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (k : ℚ) ^ 2 = (m : ℚ) * (m + 1) * (2 * m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  rw [h1, h2]
  constructor <;> nlinarith [mul_pos (by linarith : (0 : ℚ) < n) (by linarith : (0 : ℚ) < 3 * n - 1), mul_pos (by linarith : (0 : ℚ) < n) (by linarith : (0 : ℚ) < 3 * n + 1)]
