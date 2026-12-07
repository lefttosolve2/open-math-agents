import OMAStatements.S_mse_3523461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3523461.main := by
  intro α β γ h
  have hg : γ = α + β - Real.pi := by linarith
  subst hg
  rw [Real.sin_sub_pi, Real.cos_sub_pi, Real.sin_add, Real.cos_add]
  have ha := Real.sin_sq_add_cos_sq α
  have hb := Real.sin_sq_add_cos_sq β
  linear_combination (-(Real.sin α) ^ 2) * hb + (-(Real.sin β) ^ 2) * ha
