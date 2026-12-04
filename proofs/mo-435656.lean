import OMAStatements.S_mo_435656

-- Problem: mo-435656
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  refine ⟨fun G _ ⟨c, hc⟩ => ?_, by simp⟩
  have hc1 : c = 1 := by rw [← hc 1 1]; simp
  rw [commutator_eq_closure, Subgroup.closure_eq_bot_iff]
  rintro x ⟨a, b, rfl⟩
  simp [hc, hc1]
