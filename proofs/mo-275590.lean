import OMAStatements.S_mo_275590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨(contDiff_fst.pow 2).add (contDiff_snd.pow 2), ?_, ?_⟩
  · intro x y
    constructor
    · have h := (hasDerivAt_pow 2 x).add_const (y ^ 2)
      exact h.congr_deriv (by norm_num)
    · have h := (hasDerivAt_pow 2 y).const_add (x ^ 2)
      exact h.congr_deriv (by norm_num)
  · intro x y r hr h
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hx, hy⟩ := hcon
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0 hy0
    nlinarith [mul_pos hr hr]
