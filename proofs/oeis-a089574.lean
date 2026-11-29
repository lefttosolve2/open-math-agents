import OMAStatements.S_oeis_a089574

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a089574.main := by
  intro m
  have key : OMA.S_oeis_a089574.P (m + 1)
      = OMA.S_oeis_a089574.P m + OMA.S_oeis_a089574.a (m + 1) := by
    simp only [OMA.S_oeis_a089574.P, OMA.S_oeis_a089574.a, Nat.add_sub_cancel,
      Nat.choose_succ_succ', Nat.choose_zero_right]
    ring
  rw [key, Nat.add_sub_cancel_left]
