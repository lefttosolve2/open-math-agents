import OMAStatements.S_mo_269421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  intro R S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Matrix.diagonal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Matrix.diagonal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Matrix.diagonal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Matrix.diagonal]
  · simp [R, Matrix.det_diagonal, Fin.prod_univ_succ]
  · simp [S, Matrix.det_diagonal, Fin.prod_univ_succ]
  · simp [R, S, Matrix.det_diagonal, Fin.prod_univ_succ]
