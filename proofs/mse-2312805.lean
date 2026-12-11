import OMAStatements.S_mse_2312805
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2312805.main := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (5 * Real.pi / 36) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc : 0 < Real.cos (5 * Real.pi / 36) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : (Real.sin (Real.pi / 9) + Real.cos (Real.pi / 9)) ^ 2 = 1 + Real.sin (2 * Real.pi / 9) := by
    rw [show 2 * Real.pi / 9 = 2 * (Real.pi / 9) by ring, Real.sin_two_mul]
    linear_combination Real.sin_sq_add_cos_sq (Real.pi / 9)
  rw [h1, show 2 * Real.pi / 9 = Real.pi / 2 - 2 * (5 * Real.pi / 36) by ring, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub, Real.cos_two_mul, Real.sin_two_mul, Real.cot_eq_cos_div_sin,
    div_eq_div_iff (mul_pos (mul_pos two_pos hs) hc).ne' hs.ne']
  ring
