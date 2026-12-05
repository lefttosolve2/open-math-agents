import OMAStatements.S_mo_298082
import Mathlib

/-!
The second difference of a constant function is c + c - 2c = 0, so the integrand vanishes
pointwise and the integral is zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_298082.main := by
  intro X _ _ _ μ x c e
  have h : ∀ y : X, (c + c - 2 * c) / dist x y ^ e = 0 := fun y => by
    rw [show c + c - 2 * c = 0 by ring, zero_div]
  simp only [h, MeasureTheory.integral_zero]
