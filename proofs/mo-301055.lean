import OMAStatements.S_mo_301055

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hk x hx
  obtain ⟨a,rfl⟩ := hx
  rw [← pow_mul, ← pow_mul, show 2 * ((k + 1) * 2) = Fintype.card K + 1 by omega,
    pow_succ, FiniteField.pow_card]
  ring
