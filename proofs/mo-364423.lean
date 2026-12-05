import OMAStatements.S_mo_364423

open Matrix
theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A hA x y
  rw [dotProduct_comm (A.mulVec x) (A.mulVec y), ← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]