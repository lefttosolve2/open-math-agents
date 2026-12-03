import OMAStatements.S_mo_249475
import Mathlib

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  intro A B
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 1) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at this
