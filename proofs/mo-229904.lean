import OMAStatements.S_mo_229904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h 1 1 0 (by norm_num)
    have h2 := congrFun (congrFun h1 0) 1
    simp [OMA.S_mo_229904.x₁, OMA.S_mo_229904.x₂, Matrix.mul_apply, Fin.sum_univ_three] at h2
  · intro a b c hac
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_229904.x₁, OMA.S_mo_229904.x₂, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | ring1
        | (field_simp; ring1)
        | field_simp
