import OMAStatements.S_mo_438524

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact IsCyclic.exists_generator (α := (ZMod p)ˣ)
