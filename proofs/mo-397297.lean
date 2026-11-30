import OMAStatements.S_mo_397297

theorem OMA.solution : type_of% @OMA.S_mo_397297.main := by
  intro x y
  rw [Matrix.charpoly_fin_two, Matrix.det_fin_two]
  simp [Matrix.trace, Fin.sum_univ_two]
