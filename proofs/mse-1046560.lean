import OMAStatements.S_mse_1046560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1046560.main := by
  intro x h0 h1
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, div_add_div _ _ hc.ne' hs.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sin x - Real.cos x)]
