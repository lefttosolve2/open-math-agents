import OMAStatements.S_mo_269421
import Mathlib

open MeasureTheory Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  intro R S
  have hR : R * R = 1 := by
    simp only [R, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  have hS : S * S = 1 := by
    simp only [S, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  have hRd : R.det = -1 := by simp [R, Matrix.det_diagonal, Fin.prod_univ_two]
  have hSd : S.det = -1 := by simp [S, Matrix.det_diagonal, Fin.prod_univ_three]
  refine ⟨?_, ?_, hR, hS, hRd, hSd, by rw [hRd, hSd]; norm_num⟩
  · simp only [R, Matrix.diagonal_transpose]; exact hR
  · simp only [S, Matrix.diagonal_transpose]; exact hS
