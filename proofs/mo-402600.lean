import OMAStatements.S_mo_402600

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  intro a b ha hb
  rw [jacobiSym.quadratic_reciprocity' ha hb, qrSign.neg_one_pow hb ha]
  ring_nf
