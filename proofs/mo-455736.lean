import OMAStatements.S_mo_455736

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := fun p _ h1 h2 => by
  have := h1.eq_one_or_self_of_dvd 3; have := h2.eq_one_or_self_of_dvd 3; have := p.mod_lt three_pos; interval_cases h : p % 3 <;> omega
