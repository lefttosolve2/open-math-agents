import OMAStatements.S_mse_4275780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4275780.main := by
  intro a b c d ha hab hc hcd
  have h1 : 0 < d + a := by linarith
  have h2 : 0 < d + b := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)]
