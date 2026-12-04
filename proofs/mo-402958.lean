import OMAStatements.S_mo_402958

-- Problem: mo-402958
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_402958.main := by
  intro d a w ha
  have hS : 0 ≤ ∑ j, (w j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  exact ⟨one_div_pos.2 (by linarith), one_div_le_one_div_of_le ha (by linarith)⟩
