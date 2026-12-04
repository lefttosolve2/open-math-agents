import OMAStatements.S_mo_140820

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA h
  have := Matrix.add_mul_mul_inv_eq_sub A U 1 U.transpose hA isUnit_one (by rwa [inv_one])
  rwa [Matrix.mul_one, inv_one] at this
