import Mathlib

/-!
# A reducible cubic over ZMod 7

The question asks to show that x^3 + 3x^2 + 2x + 4 is reducible over Z/7Z.
Formalized here: the polynomial X^3 + 3X^2 + 2X + 4 over `ZMod 7` is not irreducible.

Source: https://math.stackexchange.com/questions/1072742
-/

namespace OMA.S_mse_1072742

theorem main : ¬ Irreducible (Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 4 : Polynomial (ZMod 7)) := by
  sorry

end OMA.S_mse_1072742
