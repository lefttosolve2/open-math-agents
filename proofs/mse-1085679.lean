import OMAStatements.S_mse_1085679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1085679.main := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  first
    | simpa [div_eq_inv_mul] using h
    | (convert h using 2 <;> simp [div_eq_inv_mul])
