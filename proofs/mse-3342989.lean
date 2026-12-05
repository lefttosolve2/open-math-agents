import OMAStatements.S_mse_3342989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3342989.main := by
  intro a b c h ha hb hc
  have hc' : c = Real.pi / 2 - (a + b) := by linarith
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp
  rw [hc', Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_add, Real.cos_add]
  ring
