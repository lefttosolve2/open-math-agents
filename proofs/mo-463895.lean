import OMAStatements.S_mo_463895
import Mathlib

open OMA.S_mo_463895

theorem OMA.solution : type_of% @OMA.S_mo_463895.main := by
  intro q
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro a b h
    constructor
    · simpa [M] using congr_fun (congr_fun h 0) 0
    · simpa [M] using congr_fun (congr_fun h 0) 1
