import OMAStatements.S_mse_547928
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_547928.main := by
  have r2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have r0 : 0 < Real.sqrt 2 := by positivity
  constructor
  · refine ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, by positivity, by positivity, by linear_combination (1 / 2 : ℝ) * r2, ?_⟩
    have e : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by linear_combination (1 / 4 : ℝ) * r2
    rw [e]
    ring
  · rintro v ⟨a, b, ha, hb, h, rfl⟩
    have hab : 0 < a * b := mul_pos ha hb
    have hs2 : (a + b) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (a - b)]
    have hsr : a + b ≤ Real.sqrt 2 := (Real.le_sqrt (by linarith) (by norm_num)).2 hs2
    have e : 2 * (((a + b) - 2 - Real.sqrt 2) * (a * b) + 1) = ((a + b) - Real.sqrt 2) * ((a + b) ^ 2 - 2 * (a + b) - 1 - 2 * Real.sqrt 2) := by
      linear_combination (-(a + b - 2 - Real.sqrt 2)) * h + (-2 : ℝ) * r2
    have f1 : 0 ≤ Real.sqrt 2 - (a + b) := by linarith
    have f2 : (a + b) ^ 2 - 2 * (a + b) - 1 - 2 * Real.sqrt 2 ≤ 0 := by nlinarith
    have key : 0 ≤ ((a + b) - 2 - Real.sqrt 2) * (a * b) + 1 := by
      nlinarith [mul_nonneg f1 (neg_nonneg.2 f2)]
    have hinv : 2 + Real.sqrt 2 - (a + b) ≤ 1 / (a * b) := by
      rw [le_div_iff₀ hab]
      nlinarith [key]
    linarith
