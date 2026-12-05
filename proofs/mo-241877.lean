import OMAStatements.S_mo_241877

-- Problem: mo-241877
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · ext <;> simp [OMA.S_mo_241877.coneD, hd]
  · ext <;> simp [OMA.S_mo_241877.coneD, OMA.S_mo_241877.coneH]
  · simp [OMA.S_mo_241877.coneD]
