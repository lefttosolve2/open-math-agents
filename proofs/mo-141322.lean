import OMAStatements.S_mo_141322
import Mathlib

open OMA.S_mo_141322

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  have e3 : Matrix.scalar (Fin 3) x - M 3 a =
      !![x, -a, 0; -a, x, -a ^ 2; 0, -a ^ 2, x] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, w, Matrix.scalar_apply, Matrix.diagonal]
  have e4 : Matrix.scalar (Fin 4) x - M 4 a =
      !![x, -a, 0, 0; -a, x, -a ^ 2, 0; 0, -a ^ 2, x, -a ^ 2; 0, 0, -a ^ 2, x] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, w, Matrix.scalar_apply, Matrix.diagonal]
  constructor
  · rw [e3, Matrix.det_fin_three]
    simp
    ring
  · rw [e4, Matrix.det_succ_row_zero]
    have s : (Fin.succAbove (1 : Fin 4) (2 : Fin 3)) = 3 := by decide
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, s]
    ring
