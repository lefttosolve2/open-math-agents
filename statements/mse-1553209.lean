import Mathlib

/-!
# If A is similar to B and A is invertible then B is invertible

The question asks whether `A` invertible implies `B` invertible when `A` and `B` are similar.
Formalized here: for square matrices over a commutative ring, with similarity written as
`P * B = A * P` for an invertible `P`.

Source: https://math.stackexchange.com/questions/1553209
-/

namespace OMA.S_mse_1553209

theorem main : ∀ (n : Type) [Fintype n] [DecidableEq n] (R : Type) [CommRing R] (A B P : Matrix n n R),
    IsUnit P → P * B = A * P → IsUnit A → IsUnit B := by
  sorry

end OMA.S_mse_1553209
