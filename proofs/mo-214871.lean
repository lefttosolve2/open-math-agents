import OMAStatements.S_mo_214871

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  constructor
  · intro a b c d hx hy
    by_contra h
    push Not at h
    nlinarith [h.1, h.2]
  · intro m hm h
    rcases h with h | h <;> norm_num at h <;> linarith
