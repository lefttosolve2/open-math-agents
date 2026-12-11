import OMAStatements.S_mo_199402

theorem OMA.solution : type_of% @OMA.S_mo_199402.main := fun n => by
  induction n <;> simp_all [Finset.sum_Icc_succ_top] <;> and_intros <;> ring
