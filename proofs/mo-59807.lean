import OMAStatements.S_mo_59807

theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K _
  refine ⟨fun x _ => ⟨x 0 - x 1, ?_⟩, fun t => ⟨![t, 0, -t], by simp, ?_⟩, fun h => one_ne_zero (congrFun h 0)⟩ <;> ext i <;> fin_cases i <;> simp
