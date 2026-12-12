import Mathlib

/-!
# A finite nonempty linearly ordered set has a largest element

The question asks for a proof that a finite simply ordered set has a largest element.
Formalized here: a nonempty finite subset of a linear order has an element at least every other element.

Source: https://math.stackexchange.com/questions/1279398
-/

namespace OMA.S_mse_1279398

theorem main : ∀ (α : Type) [LinearOrder α] (A : Finset α), A.Nonempty → ∃ m ∈ A, ∀ a ∈ A, a ≤ m := by
  sorry

end OMA.S_mse_1279398
