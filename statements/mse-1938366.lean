import Mathlib

/-!
# In a finite field the product of two non-squares is a square

The question: in a finite field `F`, if `a` and `b` are both non-squares, show that `ab` is a square. Stated for every finite field. Non-squares are nonzero (`0 = 0²`); the quadratic character `χ` is multiplicative with `χ(a) = −1` exactly for non-squares and `χ(c) = 1` exactly for nonzero squares, so `χ(ab) = (−1)(−1) = 1`. (In characteristic `2` every element is a square and the hypothesis is never met.)

Source: https://math.stackexchange.com/questions/1938366
-/

namespace OMA.S_mse_1938366

theorem main : ∀ (F : Type) [Field F] [Fintype F] (a b : F), ¬ IsSquare a → ¬ IsSquare b → IsSquare (a * b) := by
  sorry

end OMA.S_mse_1938366
