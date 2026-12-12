import OMAStatements.S_mse_3404897
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3404897.main := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  first
    | (rw [div_eq_div_iff (by positivity) (by positivity)]; nlinarith [h3])
    | (field_simp; nlinarith [h3])
