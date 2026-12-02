import Mathlib

/-!
# A commutative ring where every nonzero element is invertible is a field

The question asks for a proof that a commutative ring `R` with more than one element, in which `aR = R` for
every nonzero `a`, is a field; with a unit, `aR = R` says `ab = 1` for some `b`.
Formalized here: a nontrivial commutative ring in which every nonzero `a` has `b` with `a * b = 1` is a field.

Source: https://math.stackexchange.com/questions/2447420
-/

namespace OMA.S_mse_2447420

theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R], (∀ a : R, a ≠ 0 → ∃ b : R, a * b = 1) → IsField R := by
  sorry

end OMA.S_mse_2447420
