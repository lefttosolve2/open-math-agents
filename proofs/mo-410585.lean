import OMAStatements.S_mo_410585

theorem OMA.solution : type_of% @OMA.S_mo_410585.main := fun n => by
  induction n <;> simp [Finset.sum_range_succ] at * <;> linarith
