import OMAStatements.S_mo_250671
import Mathlib

/-!
The discriminant of a quadratic over the integers, reduced modulo 4, is 0 or 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have hsq : ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1 := by decide
  have hcast : (((b : ℤ) ^ 2 - 4 * a * c : ℤ) : ZMod 4)
      = (b : ZMod 4) ^ 2 - 4 * (a : ZMod 4) * (c : ZMod 4) := by
    push_cast
    ring
  rw [hcast]
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, zero_mul, sub_zero]
  exact hsq (b : ZMod 4)
