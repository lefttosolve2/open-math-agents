import OMAStatements.S_mo_364423

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A h x y
  calc
    dotProduct (A.mulVec x) (A.mulVec y) = dotProduct (A.mulVec y) (A.mulVec x) :=
      dotProduct_comm _ _
    _ = dotProduct x (A.transpose.mulVec (A.mulVec y)) :=
      (Matrix.dotProduct_transpose_mulVec A x (A.mulVec y)).symm
    _ = dotProduct x y := by
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
