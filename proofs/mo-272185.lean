import OMAStatements.S_mo_272185

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  have e : (U.conjTranspose * Y * U).conjTranspose * (U.conjTranspose * Y * U) =
      U.conjTranspose * (Y.conjTranspose * Y * U) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U U.conjTranspose, hU, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
