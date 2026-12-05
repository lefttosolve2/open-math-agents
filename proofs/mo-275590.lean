import OMAStatements.S_mo_275590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨?_, ?_, ?_⟩
  · fun_prop
  · intro x y
    constructor
    · have := (hasDerivAt_pow 2 x).add_const (y ^ 2)
      exact this.congr_deriv (by norm_num)
    · have := (hasDerivAt_pow 2 y).const_add (x ^ 2)
      exact this.congr_deriv (by norm_num)
  · intro x y r hr h
    by_contra hc
    push Not at hc
    have hx : x = 0 := by linarith [hc.1]
    have hy : y = 0 := by linarith [hc.2]
    rw [hx, hy] at h
    nlinarith
