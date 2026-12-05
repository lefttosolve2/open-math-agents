import OMAStatements.S_mo_269421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  intro R S
  have hR : R * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_succ]
  have hS : S * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_succ]
  have hRt : R.transpose = R := by simp [R, Matrix.diagonal_transpose]
  have hSt : S.transpose = S := by simp [S, Matrix.diagonal_transpose]
  have hRd : R.det = -1 := by simp [R, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hSd : S.det = -1 := by simp [S, Matrix.det_diagonal, Fin.prod_univ_succ]
  refine ⟨by rw [hRt, hR], by rw [hSt, hS], hR, hS, hRd, hSd, by rw [hRd, hSd]; norm_num⟩
