import OMAStatements.S_mo_407813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  have h1 : ∀ y : ℝ, HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
    intro y
    have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) hc
    have hf : (Real.sinh / Real.cosh) = Real.tanh := by
      funext z; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
    rw [hf] at h
    refine h.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_sq y
    field_simp
  intro x
  refine ⟨h1 x, ?_⟩
  have h2 := ((h1 x).pow 2).const_sub 1
  refine h2.congr_deriv ?_
  norm_num
