import OMAStatements.S_mo_388570

theorem OMA.solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb h
  apply max_le <;> linarith [le_max_left c d, le_max_right c d]
