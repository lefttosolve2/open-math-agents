import OMAStatements.S_mo_376076

theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, ?_⟩
  refine ⟨fun _ => (1 : ℝ), fun _ => (0 : ℝ), ?_⟩
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro x
  constructor
  · simpa using (hasDerivAt_const x (1 : ℝ))
  · simpa using (hasDerivAt_const x (0 : ℝ))
