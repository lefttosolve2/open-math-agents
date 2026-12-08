import OMAStatements.S_mse_534820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_534820.main := by
  intro x hx
  have h := (hasDerivAt_id' (x := x)).rpow (hasDerivAt_id' (x := x)) hx
  convert h using 1
  rw [Real.rpow_sub_one hx.ne', one_mul, one_mul, mul_div_cancel₀ _ hx.ne']
  ring
