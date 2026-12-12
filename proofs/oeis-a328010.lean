import OMAStatements.S_oeis_a328010

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a328010.main := by
  intro n
  unfold OMA.S_oeis_a328010.a
  rw [Function.iterate_add_apply]
  have h : OMA.S_oeis_a328010.step^[10] 17 = 17 := by decide
  rw [h]
