import OMAStatements.S_mo_234100

-- Problem: mo-234100
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  haveI : Fact (1 < p) := ⟨hp⟩
  refine ⟨?_, ZMod.natCast_self p, one_ne_zero⟩
  rintro B hB ⟨a, ha1, ha2, ha3⟩
  have h1 := (ZMod.natCast_eq_zero_iff a p).1 ha3
  have h2 := Nat.le_of_dvd (by omega) h1
  omega
