import OMAStatements.S_mo_360350

-- Problem: mo-360350
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  exact ⟨LinearMap.pi (fun _ => LinearMap.id), LinearMap.proj 0, by ext; simp⟩
