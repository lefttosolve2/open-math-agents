import OMAStatements.S_mo_463895
import Mathlib

/-!
Direct computation: `M² = q • 1`, and the entries `(0,0)` and `(0,1)` of `a • 1 + b • M` are
`a` and `b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_463895.main := by
  intro q
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_463895.M, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · intro a b h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_463895.M] at h00 h01
    exact ⟨h00, h01⟩
