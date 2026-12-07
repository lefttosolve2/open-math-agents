import OMAStatements.S_mo_350690

theorem OMA.solution : type_of% @OMA.S_mo_350690.main := fun n hn x hx => by
  have := (hasDerivAt_pow n x).unique hx
  simp at this
  rcases this with h | ⟨rfl, -⟩ <;> simp <;> omega
