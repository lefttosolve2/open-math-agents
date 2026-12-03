import OMAStatements.S_mse_1574528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1574528.main := by
  intro x y z _ _ _
  have key : ∀ t : ℝ, 4 ≤ 2 * Real.exp t + 2 / Real.exp t := by
    intro t
    have he := Real.exp_pos t
    have e : 2 * Real.exp t + 2 / Real.exp t - 4 = 2 * (Real.exp t - 1) ^ 2 / Real.exp t := by
      field_simp
      ring
    have h : 0 ≤ 2 * (Real.exp t - 1) ^ 2 / Real.exp t := by positivity
    linarith
  have h1 := key x
  have h2 := key y
  have h3 := key z
  have h12 : 4 * 4 ≤ (2 * Real.exp x + 2 / Real.exp x) * (2 * Real.exp y + 2 / Real.exp y) := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have h123 := mul_le_mul h12 h3 (by norm_num) (by positivity)
  linarith
