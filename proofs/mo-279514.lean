import OMAStatements.S_mo_279514
import Mathlib

-- Problem: Is the affine hypersurface defined by ((xz+1)^2-(yz+1)^3+axyz^2)/z smooth
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Expand the polynomial identity; at z = 0 the polynomial is 2x - 3y - 1.

open OMA.S_mo_279514 in
theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨by unfold F; ring, ?_, ?_⟩
  · unfold F
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · have h : (fun v : ℂ => F a v y 0) = fun v => 2 * v + (-3 * y - 1) := by
      funext v
      unfold F
      ring
    have hd : HasDerivAt (fun v : ℂ => 2 * v + (-3 * y - 1)) (2 * 1) x :=
      ((hasDerivAt_id x).const_mul 2).add_const _
    rw [h, hd.deriv, mul_one]
