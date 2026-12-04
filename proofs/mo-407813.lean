import OMAStatements.S_mo_407813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h1 : HasDerivAt Real.tanh (1 - (Real.tanh x) ^ 2) x := by
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
    have hf : (fun y : ℝ => Real.sinh y / Real.cosh y) = Real.tanh := by
      funext y
      exact (Real.tanh_eq_sinh_div_cosh y).symm
    have h' : HasDerivAt Real.tanh
        ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x := by
      rw [← hf]
      exact h
    refine h'.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  refine ⟨h1, ?_⟩
  have h2 := (h1.pow 2).const_sub 1
  refine h2.congr_deriv ?_
  norm_num
