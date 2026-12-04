import OMAStatements.S_mo_201517

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ f t s h0 hr
  have e1 : Finset.Icc 1 1 = {1} := by decide
  have e2 : Finset.Icc 1 2 = {1, 2} := by decide
  have e3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have e4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have h1 := hr 1 (by decide)
  have h2 := hr 2 (by decide)
  have h3 := hr 3 (by decide)
  have h4 := hr 4 (by decide)
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  simp [h0] at h1 h2 h3 h4
  rw [h4, h3, h2, h1]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring
