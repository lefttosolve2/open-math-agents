import OMAStatements.S_mo_215586

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B hA
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, mul_right_comm, Ring.inverse_mul_cancel _ hA, one_mul]
