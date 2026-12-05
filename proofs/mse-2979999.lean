import OMAStatements.S_mse_2979999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2979999.main := by
  intro x h1 h2 hc
  have hd := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hd
  have hc2 : Real.cos (x / 2) ^ 2 = 1 / 17 := by linarith
  have hs2 : Real.sin (x / 2) ^ 2 = 16 / 17 := by linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hpi := Real.pi_pos
  have hcp : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsp : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hp17 : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [eq_div_iff hp17.ne']
    have hy : (Real.sin (x / 2) * Real.sqrt 17) ^ 2 = 16 := by rw [mul_pow, h17, hs2]; norm_num
    have hy0 : 0 < Real.sin (x / 2) * Real.sqrt 17 := mul_pos hsp hp17
    generalize Real.sin (x / 2) * Real.sqrt 17 = y at hy hy0 ⊢
    nlinarith
  · rw [eq_div_iff hp17.ne']
    have hy : (Real.cos (x / 2) * Real.sqrt 17) ^ 2 = 1 := by rw [mul_pow, h17, hc2]; norm_num
    have hy0 : 0 < Real.cos (x / 2) * Real.sqrt 17 := mul_pos hcp hp17
    generalize Real.cos (x / 2) * Real.sqrt 17 = y at hy hy0 ⊢
    nlinarith
