import OMAStatements.S_mse_2632633
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2632633.main := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.arcsin (3 / 4) / 2 := ⟨_, rfl⟩
  rw [← ht]
  have hx : Real.sin (Real.arcsin (3 / 4)) = 3 / 4 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hc : Real.cos (Real.arcsin (3 / 4)) = Real.sqrt 7 / 4 := by
    rw [Real.cos_arcsin, show (1 : ℝ) - (3 / 4) ^ 2 = 7 / 4 ^ 2 by norm_num,
      Real.sqrt_div' 7 (by norm_num : (0 : ℝ) ≤ 4 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have h2t : 2 * t = Real.arcsin (3 / 4) := by rw [ht]; ring
  have e1 : 2 * Real.sin t * Real.cos t = 3 / 4 := by rw [← Real.sin_two_mul, h2t, hx]
  have e2 : 2 * Real.cos t ^ 2 - 1 = Real.sqrt 7 / 4 := by rw [← Real.cos_two_mul, h2t, hc]
  have e3 := Real.sin_sq_add_cos_sq t
  have hcpos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.neg_pi_div_two_le_arcsin (3 / 4), Real.pi_pos],
     by linarith [Real.arcsin_le_pi_div_two (3 / 4), Real.pi_pos]⟩
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcpos.ne' (by norm_num)]
  linear_combination (-4 * Real.sin t) * e1 + (-4 * Real.cos t) * e2 + (8 * Real.cos t) * e3
