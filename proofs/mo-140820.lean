import OMAStatements.S_mo_140820

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hu
  simpa using Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix (Fin 1) (Fin 1) ℝ) U.transpose hA isUnit_one (by simpa using hu)
