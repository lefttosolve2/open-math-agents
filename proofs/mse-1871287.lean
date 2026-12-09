import OMAStatements.S_mse_1871287
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1871287.main := by
  intro x y
  nlinarith [sq_nonneg (Real.cos x - Real.sin y), sq_nonneg (Real.sin x - Real.cos y), Real.sin_sq_add_cos_sq x,
    Real.sin_sq_add_cos_sq y, sq_nonneg (Real.cos x)]
