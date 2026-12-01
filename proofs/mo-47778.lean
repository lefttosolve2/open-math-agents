import OMAStatements.S_mo_47778

theorem OMA.solution : type_of% @OMA.S_mo_47778.main := by
  intro f hf
  refine ⟨fun _ => 1, Prod.snd, fun _ => 1, contDiff_const, contDiff_snd, contDiff_const, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro x y
    simp
