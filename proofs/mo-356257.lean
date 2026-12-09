import OMAStatements.S_mo_356257
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  refine ⟨by simp [Matrix.det_fin_two_of], by simp [Matrix.det_fin_two_of], ?_⟩
  simp [Matrix.det_fin_two_of]
