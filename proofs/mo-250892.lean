import OMAStatements.S_mo_250892
import Mathlib

open OMA.S_mo_250892 in
theorem OMA.solution : type_of% @OMA.S_mo_250892.main := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q, A, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [Q, Matrix.trace, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, D] <;> norm_num
