import OMAStatements.S_oeis_a008780

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a008780.main := by
  intro n
  have h5 : (n + 1).choose 5 = n.choose 4 + n.choose 5 := Nat.choose_succ_succ' n 4
  have h4 : (n + 1).choose 4 = n.choose 3 + n.choose 4 := Nat.choose_succ_succ' n 3
  have h3 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
  have h2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ' n 1
  have h1 : n.choose 1 = n := Nat.choose_one_right n
  simp only [OMA.S_oeis_a008780.a, OMA.S_oeis_a008780.p, h5, h4, h3, h2, h1]
  omega
