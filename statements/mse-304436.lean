import Mathlib

/-!
# A nonempty set of integers closed under subtraction is closed under addition

The question asks to show that a nonempty set of integers that is closed under subtraction must also be closed under addition.
Formalized here for `S : Set ℤ`.

Source: https://math.stackexchange.com/questions/304436
-/

namespace OMA.S_mse_304436

theorem main : ∀ S : Set ℤ, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) → ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
  sorry

end OMA.S_mse_304436
