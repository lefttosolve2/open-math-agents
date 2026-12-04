import OMAStatements.S_mo_251895

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h (0 : ℝ)
    norm_num at this
  · simp
  · simp
