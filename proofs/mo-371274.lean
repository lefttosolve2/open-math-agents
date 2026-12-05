import OMAStatements.S_mo_371274

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B hi
  apply eq_sub_iff_add_eq.mpr
  rw [← Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, hi, Matrix.mul_one]
