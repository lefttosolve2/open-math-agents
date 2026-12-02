import OMAStatements.S_mo_469474

theorem OMA.solution : type_of% @OMA.S_mo_469474.main := by
  intro p hp hmod
  letI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)
