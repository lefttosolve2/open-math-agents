import Mathlib

/-!
# If A is infinite then A x 2 is equipotent to A

The question asks for a proof that if `A` is infinite then `A × 2` is equipotent to `A`.
Formalized here: for an infinite type `A`, there is an equivalence `A × Bool ≃ A`.

Source: https://math.stackexchange.com/questions/1041731
-/

namespace OMA.S_mse_1041731

theorem main : ∀ (A : Type) [Infinite A], Nonempty (A × Bool ≃ A) := by
  sorry

end OMA.S_mse_1041731
