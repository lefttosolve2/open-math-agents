import OMAStatements.S_mo_371583

theorem OMA.solution : type_of% @OMA.S_mo_371583.main := by
  intro n A B C hA hB hBC _
  have hCtB : C.transpose * B = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, hB] using
      congrArg Matrix.transpose hBC
  calc
    (C * A).transpose * B = A := by
      rw [Matrix.transpose_mul, hA, mul_assoc, hCtB, mul_one]
    _ = B * (C * A) := by
      rw [← mul_assoc, hBC, one_mul]
