import Mathlib

/-!
# The lexicographic product of two well-ordered sets is well-ordered

The question asks for a proof that if `A` and `B` are well-ordered, so is `A × B` with the lexicographic order.
Formalized here: for well-founded linear orders `A, B`, the lexicographic order on `A ×ₗ B` is well-founded.

Source: https://math.stackexchange.com/questions/516491
-/

namespace OMA.S_mse_516491

theorem main : ∀ (A B : Type) [LinearOrder A] [LinearOrder B] [WellFoundedLT A] [WellFoundedLT B],
    WellFoundedLT (A ×ₗ B) := by
  sorry

end OMA.S_mse_516491
