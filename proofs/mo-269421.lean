import OMAStatements.S_mo_269421

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  dsimp only
  simp [Matrix.det_diagonal, Matrix.diagonal_mul_diagonal, Fin.prod_univ_two,
    Fin.prod_univ_three, ← Matrix.diagonal_one]
  <;> first | rfl | (congr 1; intro i; fin_cases i <;> norm_num [Matrix.cons_val_two])
