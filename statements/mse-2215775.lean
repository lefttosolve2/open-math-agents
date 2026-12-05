import Mathlib

/-!
# A linear system of congruences mod 7

The question asks for all integer solutions `(x, y)` of `6x + 3y ≡ 9 (mod 7)` and
`5x + 6y ≡ -3 (mod 7)`. The two congruences are equivalent, and both say `x ≡ 5 - 4y (mod 7)`.
Formalized here.

Source: https://math.stackexchange.com/questions/2215775
-/

namespace OMA.S_mse_2215775

theorem main : ∀ x y : ℤ, (6 * x + 3 * y ≡ 9 [ZMOD 7] ∧ 5 * x + 6 * y ≡ -3 [ZMOD 7]) ↔ x ≡ 5 - 4 * y [ZMOD 7] := by
  sorry

end OMA.S_mse_2215775
