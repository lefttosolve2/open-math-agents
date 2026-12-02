import OMAStatements.S_mse_465090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_465090.main := by
  intro E F _ _ _ _ _ _ f
  exact LinearMap.adjoint_adjoint f
