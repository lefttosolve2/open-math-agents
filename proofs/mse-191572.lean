import OMAStatements.S_mse_191572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_191572.main := by
  refine ⟨Real.exp (-(Real.pi / 2)), ?_⟩
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((Real.pi : ℂ) / 2) * Complex.I_mul_I
