import OMAStatements.S_mo_279514
import Mathlib

open OMA.S_mo_279514


theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  have e : F a x y 0 = 2*x - 3*y - 1 := by unfold F; ring
  have ef : (fun v : ℂ => F a v y 0) = fun v => 2*v - (3*y+1) := by funext v; unfold F; ring
  refine ⟨by unfold F; ring, by rw [e, sub_eq_zero], ?_⟩
  rw [ef]
  have := ((hasDerivAt_id' x).const_mul (2:ℂ)).sub_const (3*y+1)
  rw [this.deriv, mul_one]
