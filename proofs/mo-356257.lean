import OMAStatements.S_mo_356257

theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]
  · rw [Matrix.det_fin_two]
    simp [mul_comm]
