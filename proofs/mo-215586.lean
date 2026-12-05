import OMAStatements.S_mo_215586

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B h
  rw [Matrix.det_mul, mul_right_comm, A.det_nonsing_inv_mul_det h, one_mul]
