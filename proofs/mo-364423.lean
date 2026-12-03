import OMAStatements.S_mo_364423

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A h x y
  simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]
