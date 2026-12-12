import OMAStatements.S_mse_3108363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3108363.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / ((n : ℝ) + 1) < 1 / n := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h2 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hn'
  have h3 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ h1
