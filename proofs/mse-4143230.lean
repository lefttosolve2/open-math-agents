import OMAStatements.S_mse_4143230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4143230.main := by
  have hs : 0 < Real.sin (Real.pi / 9) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (Real.pi / 9) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have e1 : 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 := by ring
  have e2 : 5 * Real.pi / 18 = Real.pi / 2 - 2 * (Real.pi / 9) := by ring
  rw [e1, e2]
  simp only [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_two_mul, Real.cos_two_mul]
  rw [mul_div_assoc', div_add_div _ _ hc.ne' (mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') hc.ne'),
    div_eq_div_iff hs.ne' (mul_ne_zero hc.ne' (mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') hc.ne'))]
  linear_combination (-2 * Real.sin (Real.pi / 9) * Real.cos (Real.pi / 9)) * Real.sin_sq_add_cos_sq (Real.pi / 9)
