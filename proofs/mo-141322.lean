import OMAStatements.S_mo_141322
import Mathlib

open OMA.S_mo_141322

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  constructor
  · rw [Matrix.det_fin_three]
    simp [M, w, Matrix.scalar_apply, Matrix.sub_apply]
    ring
  · have hM : Matrix.scalar (Fin 4) x - M 4 a =
        !![x, -a, 0, 0; -a, x, -a ^ 2, 0; 0, -a ^ 2, x, -a ^ 2; 0, 0, -a ^ 2, x] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, w, Matrix.scalar_apply, Matrix.sub_apply]
    have e : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
    rw [hM, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
    simp [e]
    ring
