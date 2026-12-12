import OMAStatements.S_mse_4694159
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4694159.main := by
  intro x hx
  constructor
  · intro h
    have h0 := Real.sqrt_nonneg (1 - |x|)
    have h1 := (abs_le.mp hx).2
    linarith
  · rintro rfl
    norm_num
