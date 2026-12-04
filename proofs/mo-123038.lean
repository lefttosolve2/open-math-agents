import OMAStatements.S_mo_123038

-- Problem: mo-123038
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hs : (1 - x^2 - y^2) ≠ 0 := by nlinarith
  field_simp
  ring
