import OMAStatements.S_mo_510456

theorem OMA.solution : type_of% @OMA.S_mo_510456.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (unfold OMA.S_mo_510456.FirstAt; decide)
