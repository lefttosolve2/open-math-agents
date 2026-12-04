import OMAStatements.S_mse_642523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_642523.main := by
  intro a b c ha hb hc h
  have key : ∀ t : ℝ, 0 < t → 2 * t ≤ t ^ 3 + 2 / (t ^ 2 + 1) := by
    intro t ht
    have h1 : 2 * t - t ^ 3 ≤ 2 / (t ^ 2 + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (t - 1)) (by positivity : (0:ℝ) ≤ t ^ 3 + 2 * t ^ 2 + 2 * t + 2)]
    linarith
  have F1 : 2 * a + 2 * b ≤ a ^ 3 + 2 * b + 2 / (a ^ 2 + 1) := by linarith [key a ha]
  have F2 : 2 * b + 2 * c ≤ b ^ 3 + 2 * c + 2 / (b ^ 2 + 1) := by linarith [key b hb]
  have F3 : 2 * c + 2 * a ≤ c ^ 3 + 2 * a + 2 / (c ^ 2 + 1) := by linarith [key c hc]
  have hprod : 64 ≤ (2 * a + 2 * b) * (2 * b + 2 * c) * (2 * c + 2 * a) := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]
  calc (64 : ℝ) ≤ (2 * a + 2 * b) * (2 * b + 2 * c) * (2 * c + 2 * a) := hprod
    _ ≤ (a ^ 3 + 2 * b + 2 / (a ^ 2 + 1)) * (b ^ 3 + 2 * c + 2 / (b ^ 2 + 1)) * (c ^ 3 + 2 * a + 2 / (c ^ 2 + 1)) :=
      mul_le_mul (mul_le_mul F1 F2 (by positivity) (by positivity)) F3 (by positivity) (by positivity)
