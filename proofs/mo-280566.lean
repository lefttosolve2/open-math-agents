import OMAStatements.S_mo_280566

-- Problem: mo-280566
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν h
  have h1 := Nat.ModEq.pow_totient h
  simpa [Nat.totient_prime_pow Nat.prime_two (show 0 < ν by omega)] using h1
