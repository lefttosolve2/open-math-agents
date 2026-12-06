import OMAStatements.S_mse_1025469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1025469.main := by
  intro m n A x
  constructor
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · intro h
    have h1 : dotProduct x ((A.transpose * A).mulVec x) = dotProduct (A.mulVec x) (A.mulVec x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h, dotProduct_zero] at h1
    exact dotProduct_self_eq_zero.mp h1.symm
