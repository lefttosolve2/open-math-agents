import OMAStatements.S_mo_275590
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨by fun_prop, fun x y => ⟨?_, ?_⟩, fun x y r hr h => ?_⟩
  · exact ((hasDerivAt_pow 2 x).add_const (y ^ 2)).congr_deriv (by simp <;> ring)
  · exact ((hasDerivAt_pow 2 y).const_add (x ^ 2)).congr_deriv (by simp <;> ring)
  · by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    subst hx hy
    nlinarith
