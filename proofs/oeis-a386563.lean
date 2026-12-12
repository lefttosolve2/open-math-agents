import OMAStatements.S_oeis_a386563

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a386563.main := by
  intro n
  simp only [OMA.S_oeis_a386563.a]
  have h : (n - 1) % 14 < 14 := Nat.mod_lt _ (by norm_num)
  interval_cases hidx : (n - 1) % 14 <;> norm_num [hidx]
