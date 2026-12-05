import Mathlib

/-!
# If ST and T are invertible then S is invertible

The question asks how to show that `S` is invertible when `ST` and `T` are invertible.
Formalized here: that statement for square matrices over a commutative ring.

Source: https://math.stackexchange.com/questions/607751
-/

namespace OMA.S_mse_607751

theorem main : ∀ (n : Type) [Fintype n] [DecidableEq n] (R : Type) [CommRing R] (S T : Matrix n n R),
    IsUnit T → IsUnit (S * T) → IsUnit S := by
  sorry

end OMA.S_mse_607751
