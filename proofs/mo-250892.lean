import OMAStatements.S_mo_250892

open OMA.S_mo_250892


theorem OMA.solution : type_of% @OMA.S_mo_250892.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  · simp [Q, Matrix.trace, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, D]
  · norm_num
