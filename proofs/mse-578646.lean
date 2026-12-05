import OMAStatements.S_mse_578646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_578646.main := by
  intro ε hε
  refine ⟨min 1 (12 * ε), lt_min one_pos (by linarith), fun x hx => ?_⟩
  have h1 : |x - 3| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - 3| < 12 * ε := lt_of_lt_of_le hx (min_le_right _ _)
  have h3 := abs_lt.mp h1
  have hx1 : 0 < x + 1 := by linarith
  have hx2 : x + 1 ≠ 0 := hx1.ne'
  have e : 1 / (x + 1) - 1 / 4 = (3 - x) / (4 * (x + 1)) := by
    rw [div_sub_div _ _ hx2 (by norm_num : (4 : ℝ) ≠ 0)]
    ring
  rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * (x + 1)), div_lt_iff₀ (by linarith),
    abs_sub_comm]
  nlinarith [mul_pos hε (by linarith : (0 : ℝ) < x - 2)]
