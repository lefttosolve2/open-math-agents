import OMAStatements.S_mse_1279195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1279195.main := by
  intro p hp
  have h1 : Real.tan (160 * Real.pi / 180) = -p := by
    rw [show 160 * Real.pi / 180 = Real.pi - 20 * Real.pi / 180 by ring, Real.tan_pi_sub, hp]
  have h2 : Real.tan (110 * Real.pi / 180) = -p⁻¹ := by
    rw [show 110 * Real.pi / 180 = Real.pi - (Real.pi / 2 - 20 * Real.pi / 180) by ring, Real.tan_pi_sub, Real.tan_pi_div_two_sub, hp]
  have hp0 : 0 < p := by
    rw [← hp]
    apply Real.tan_pos_of_pos_of_lt_pi_div_two <;> linarith [Real.pi_pos]
  have hpi : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0.ne.symm
  have hden : 1 + -p * -p⁻¹ ≠ 0 := by
    rw [neg_mul_neg, hpi]
    norm_num
  rw [h1, h2, div_eq_div_iff hden (mul_ne_zero two_ne_zero hp0.ne.symm)]
  linear_combination (1 + p ^ 2) * hpi
