import OMAStatements.S_oeis_a357061

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a357061.main := by
  intro n hodd h5 h
  by_cases hl : n < 42
  · interval_cases n <;> simp_all [OMA.S_oeis_a357061.a, Nat.odd_iff] <;> omega
  · have h0 : OMA.S_oeis_a357061.a n = 0 := by
      unfold OMA.S_oeis_a357061.a
      rw [List.getD_eq_default _ _ (by simp; omega)]
    have hpos : 0 < 8 * n ^ 2 + 4 := by positivity
    omega
