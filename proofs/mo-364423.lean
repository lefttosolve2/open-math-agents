import OMAStatements.S_mo_364423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A h x y
  have h1 : dotProduct (A.mulVec x) (A.mulVec y)
      = dotProduct x (A.transpose.mulVec (A.mulVec y)) := by
    rw [Matrix.dotProduct_mulVec x A.transpose (A.mulVec y), Matrix.vecMul_transpose]
  rw [h1, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
