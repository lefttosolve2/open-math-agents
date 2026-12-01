import OMAStatements.S_mo_463895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_463895.main := by
  intro q
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_463895.M, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · intro a b h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_463895.M] at h0 h1
    exact ⟨h0, h1⟩
