import OMAStatements.S_mo_215895

theorem OMA.solution : type_of% @OMA.S_mo_215895.main := by
  intro edges hedge
  refine ⟨fun n => n % 2, fun n => by dsimp; omega, ?_⟩
  intro e he
  obtain ⟨i, rfl⟩ := hedge e he
  exact ⟨i, by simp, i+1, by simp, by dsimp; omega⟩
