import OMAStatements.S_mo_249475
import Mathlib

open scoped Matrix

 theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  dsimp
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hentry := congrFun (congrFun h 0) 0
    norm_num at hentry
    norm_cast
