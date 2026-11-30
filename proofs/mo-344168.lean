import OMAStatements.S_mo_344168
import Mathlib

open OMA.S_mo_344168

theorem OMA.solution : type_of% @OMA.S_mo_344168.main := by
  intro a
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [homotopy, inverseHomotopy, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [homotopy, inverseHomotopy, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [homotopy]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [homotopy, Matrix.one_apply]
