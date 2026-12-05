import OMAStatements.S_mo_221884

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, ?_⟩
  intro h
  have hpos : 0 < x^2+y^2 := by
    rcases h with hx | hy
    · have := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg y]
    · have := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg x]
  nlinarith