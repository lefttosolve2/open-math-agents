import Mathlib

/-!
# Inverses are unique for an associative operation with identity

The question asks whether an inverse of an element under a binary operation with identity `e` is unique: if `a*b = b*a = e` and `a*c = c*a = e`, is `b = c`?
Formalized here: for an associative operation with identity (a monoid), `b = c`.

Source: https://math.stackexchange.com/questions/3112440
-/

namespace OMA.S_mse_3112440

theorem main : ∀ (M : Type) [Monoid M] (a b c : M), a * b = 1 → b * a = 1 → a * c = 1 → c * a = 1 → b = c := by
  sorry

end OMA.S_mse_3112440
