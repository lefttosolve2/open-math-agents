import OMAStatements.S_mse_1640914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1640914.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← Real.sqrt_div (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ((n : ℝ) + 1)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have e : ((2 * (n : ℝ) + 1) / (2 * n + 2)) ^ 2 - n / (n + 1) = 1 / (2 * (n : ℝ) + 2) ^ 2 := by
    field_simp
    ring
  have : 0 < 1 / (2 * (n : ℝ) + 2) ^ 2 := by positivity
  linarith
