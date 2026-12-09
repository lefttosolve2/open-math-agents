import OMAStatements.S_mo_376076
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, fun _ => 1, fun _ => 0, rfl, fun x => ⟨hasDerivAt_const x (1:ℝ), ?_⟩, rfl, rfl⟩
  exact (hasDerivAt_const x (0:ℝ)).congr_deriv (by show (0:ℝ) = -(-c) * 1 - c * 1; ring)
