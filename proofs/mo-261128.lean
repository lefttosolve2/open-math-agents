import OMAStatements.S_mo_261128

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_261128.main := by
  refine ⟨?_, ?_, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)), ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
  · unfold Function.Injective; decide
  · unfold Function.Injective; decide
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · unfold Function.Injective; decide
  · unfold Function.Injective; decide
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
