import OMAStatements.S_mse_1924125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1924125.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have h1 : 0 < 1 / (n : ℝ) := by positivity
  have h2 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hpos]
    linarith
  have h3 : 0 < Real.sin (1 / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_gt_three])
  exact mul_pos hpos h3
