import OMAStatements.S_mo_250892
open OMA.S_mo_250892
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_250892.main := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · norm_num [Q, Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, D, Matrix.add_apply]
