import OMAStatements.S_mo_191179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  refine ⟨by unfold OMA.S_mo_191179.u; fun_prop, fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, by ring, ?_⟩
  · unfold OMA.S_mo_191179.u
    have h := ((hasDerivAt_pow 2 x).const_mul C).sub_const (A * y ^ 2)
    exact h.congr_deriv (by ring)
  · unfold OMA.S_mo_191179.u
    have h := ((hasDerivAt_pow 2 y).const_mul A).const_sub (C * x ^ 2)
    exact h.congr_deriv (by ring)
  · exact ((hasDerivAt_id' x).const_mul (2 * C)).congr_deriv (by ring)
  · exact hasDerivAt_const _ _
  · exact ((hasDerivAt_id' y).const_mul (-2 * A)).congr_deriv (by ring)
  · simp only [OMA.S_mo_191179.u]
    intro h
    apply hA
    linarith
