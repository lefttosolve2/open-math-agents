import OMAStatements.S_mo_275590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro x y
    constructor
    · simpa using ((hasDerivAt_pow 2 x).add_const (y^2))
    · simpa using ((hasDerivAt_pow 2 y).const_add (x^2))
  · intro x y r hr h
    by_contra! hn
    have hx : x = 0 := by linarith [hn.1]
    have hy : y = 0 := by linarith [hn.2]
    rw [hx, hy] at h
    nlinarith [sq_pos_of_pos hr]
