import OMAStatements.S_mse_442404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_442404.main := by
  have hc : ContinuousOn (fun x : ℝ => x * Real.sin x) (Set.Icc (2 * Real.pi) (2 * Real.pi + Real.pi / 2)) :=
    (continuous_id.mul Real.continuous_sin).continuousOn
  have hab : 2 * Real.pi ≤ 2 * Real.pi + Real.pi / 2 := by linarith [Real.pi_pos]
  have ha : (2 * Real.pi) * Real.sin (2 * Real.pi) = 0 := by rw [Real.sin_two_pi, mul_zero]
  have hb : (2 * Real.pi + Real.pi / 2) * Real.sin (2 * Real.pi + Real.pi / 2) = 2 * Real.pi + Real.pi / 2 := by
    rw [show 2 * Real.pi + Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi_div_two, mul_one]
  have h2 : (2 : ℝ) ∈ Set.Icc ((2 * Real.pi) * Real.sin (2 * Real.pi)) ((2 * Real.pi + Real.pi / 2) * Real.sin (2 * Real.pi + Real.pi / 2)) := by
    rw [ha, hb]
    constructor <;> linarith [Real.pi_gt_three]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab hc h2
  exact ⟨x, hx⟩
