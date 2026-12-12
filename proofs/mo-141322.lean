import OMAStatements.S_mo_141322

-- Problem: mo-141322
-- Credit: @Kaarssteun

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  constructor
  · rw [Matrix.det_fin_three]
    simp [OMA.S_mo_141322.M, OMA.S_mo_141322.w]
    ring
  · rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, OMA.S_mo_141322.M, OMA.S_mo_141322.w,
      Matrix.diagonal_apply, Fin.succAbove]
    ring
