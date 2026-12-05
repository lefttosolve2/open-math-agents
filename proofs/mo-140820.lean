import OMAStatements.S_mo_140820

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hU
  have h : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ + U.transpose * A⁻¹ * U) := by
    simpa only [inv_one] using hU
  simpa only [inv_one, Matrix.mul_one] using
    Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix (Fin 1) (Fin 1) ℝ)
      U.transpose hA isUnit_one h
