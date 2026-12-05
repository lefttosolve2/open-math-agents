import OMAStatements.S_mse_3100809
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3100809.main := by
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 ≤ Real.sqrt ((n : ℝ) ^ 2 + n) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt ((n : ℝ) ^ 2 + n) ^ 2 = (n : ℝ) ^ 2 + n := Real.sq_sqrt (by positivity)
  have L : ∀ u v : ℝ, 0 ≤ v → u ^ 2 < v ^ 2 → u < v := by
    intro u v hv h
    nlinarith [sq_nonneg (u - v)]
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    have key : (n : ℝ) * (2 * n + 2) < Real.sqrt ((n : ℝ) ^ 2 + n) * (2 * n + 1) := by
      apply L _ _ (mul_nonneg hs0 (by positivity))
      rw [mul_pow, mul_pow, hs2]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < n) (by linarith : (0 : ℝ) < n + 1)]
    nlinarith
  · have key : Real.sqrt ((n : ℝ) ^ 2 + n) < (n : ℝ) + 1 / 2 := by
      apply L _ _ (by positivity)
      rw [hs2]
      nlinarith
    linarith
