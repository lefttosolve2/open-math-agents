import Mathlib

/-!
# (A ∩ C) ∪ (B ∩ C) = C − (A ∩ B) is not an identity

The question asks whether `(A ∩ C) ∪ (B ∩ C) = C − (A ∩ B)` is correct for all sets.
Formalized as the answer: it is not; it fails for some sets (of natural numbers).

Source: https://math.stackexchange.com/questions/1991442
-/

namespace OMA.S_mse_1991442

theorem main : ¬ ∀ A B C : Set ℕ, (A ∩ C) ∪ (B ∩ C) = C \ (A ∩ B) := by
  sorry

end OMA.S_mse_1991442
