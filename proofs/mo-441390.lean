import OMAStatements.S_mo_441390

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h hA hB
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.trace_fin_two]
    ring
  · simp [Matrix.trace_fin_two]
    linear_combination -2 * hA
  · rw [← Matrix.adjugate_fin_two_of, Matrix.mul_adjugate,
      Matrix.det_fin_two_of, hB, one_smul]
