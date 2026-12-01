import OMAStatements.S_mo_141322

private lemma sa00 : (Fin.succAbove (0 : Fin 4) 0) = 1 := by decide
private lemma sa01 : (Fin.succAbove (0 : Fin 4) 1) = 2 := by decide
private lemma sa02 : (Fin.succAbove (0 : Fin 4) 2) = 3 := by decide
private lemma sa10 : (Fin.succAbove (1 : Fin 4) 0) = 0 := by decide
private lemma sa11 : (Fin.succAbove (1 : Fin 4) 1) = 2 := by decide
private lemma sa12 : (Fin.succAbove (1 : Fin 4) 2) = 3 := by decide
private lemma sa20 : (Fin.succAbove (2 : Fin 4) 0) = 0 := by decide
private lemma sa21 : (Fin.succAbove (2 : Fin 4) 1) = 1 := by decide
private lemma sa22 : (Fin.succAbove (2 : Fin 4) 2) = 3 := by decide
private lemma sa30 : (Fin.succAbove (3 : Fin 4) 0) = 0 := by decide
private lemma sa31 : (Fin.succAbove (3 : Fin 4) 1) = 1 := by decide
private lemma sa32 : (Fin.succAbove (3 : Fin 4) 2) = 2 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  constructor
  · rw [Matrix.det_fin_three]
    simp [OMA.S_mo_141322.M, OMA.S_mo_141322.w, Matrix.scalar, Matrix.of_apply,
      Matrix.sub_apply, Matrix.diagonal_apply]
    ring
  · rw [Matrix.det_succ_row_zero]
    simp [OMA.S_mo_141322.M, OMA.S_mo_141322.w, Matrix.scalar, Matrix.of_apply,
      Matrix.sub_apply, Matrix.submatrix_apply, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.det_fin_three, Matrix.diagonal_apply,
      sa00, sa01, sa02, sa10, sa11, sa12, sa20, sa21, sa22, sa30, sa31, sa32,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
