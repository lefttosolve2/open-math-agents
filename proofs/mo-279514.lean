import OMAStatements.S_mo_279514
import Mathlib

-- Expand the polynomial identity; at z = 0 the polynomial is 2x - 3y - 1, linear in x
-- with slope 2.

open OMA.S_mo_279514 in
theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  have h0 : ∀ v : ℂ, F a v y 0 = 2 * v - 3 * y - 1 := by
    intro v; unfold F; ring
  refine ⟨by unfold F; ring, ?_, ?_⟩
  · rw [h0 x]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · have hf : (fun v : ℂ => F a v y 0) = fun v : ℂ => 2 * v - 3 * y - 1 := funext h0
    rw [hf]
    have hd : HasDerivAt (fun v : ℂ => 2 * v - 3 * y - 1) (2 * 1) x :=
      (((hasDerivAt_id x).const_mul 2).sub_const (3 * y)).sub_const 1
    rw [hd.deriv, mul_one]
