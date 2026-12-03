import OMAStatements.S_mo_423769

theorem OMA.solution : type_of% @OMA.S_mo_423769.main := by
  intro n b c
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp_all [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]