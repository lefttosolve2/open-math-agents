import OMAStatements.S_mo_376076

theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, fun _ => 1, fun _ => 0, rfl, ?_, rfl, rfl⟩
  intro x
  refine ⟨hasDerivAt_const x (1 : ℝ), ?_⟩
  have hz : -(-c) * 1 - c * 1 = (0 : ℝ) := by ring
  rw [hz]
  exact hasDerivAt_const x (0 : ℝ)
