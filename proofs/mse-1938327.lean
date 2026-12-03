import OMAStatements.S_mse_1938327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1938327.main := by
  intro z
  have h1 : -‖z‖ ≤ z.re := by
    first
      | exact (abs_le.mp (Complex.abs_re_le_norm z)).1
      | exact (abs_le.mp (Complex.abs_re_le_abs z)).1
  first | rw [Complex.norm_exp] | rw [Complex.abs_exp]
  exact Real.exp_le_exp.mpr h1
