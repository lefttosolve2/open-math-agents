import OMAStatements.S_mo_282404

theorem OMA.solution : type_of% @OMA.S_mo_282404.main := by
  intro n V w v
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring
