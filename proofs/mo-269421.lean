import OMAStatements.S_mo_269421

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  · norm_num [Matrix.det_diagonal, Fin.prod_univ_succ]
  · norm_num [Matrix.det_diagonal, Fin.prod_univ_succ]
  · norm_num [Matrix.det_diagonal, Fin.prod_univ_succ]