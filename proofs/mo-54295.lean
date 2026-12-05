import OMAStatements.S_mo_54295

open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_mo_54295.main := by
  intro n X Y
  rw [Matrix.add_mulVec, Matrix.vec_add, Matrix.kronecker_mulVec_vec,
    Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
