import OMAStatements.S_mo_365106
import Mathlib

open MeasureTheory Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  intro X Y
  have hX2 : X ^ 2 = !![0,0,0,0; 0,0,0,0; 0,0,0,0; 1,0,0,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, sq, Matrix.mul_apply, Fin.sum_univ_four]
  have hY2 : Y ^ 2 = !![0,0,0,0; 0,0,0,0; 0,0,0,0; 1,0,0,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, sq, Matrix.mul_apply, Fin.sum_univ_four]
  have hXY : X * Y = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
  have hYX : Y * X = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
  have hX3 : X ^ 3 = 0 := by
    rw [pow_succ, hX2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  have hY3 : Y ^ 3 = 0 := by
    rw [pow_succ, hY2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨by rw [hX2, hY2], ?_, hXY, hYX, hX3, hY3⟩
  rw [hX2]
  intro h
  have := congrFun (congrFun h 3) 0
  simp at this
