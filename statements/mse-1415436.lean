import Mathlib

/-!
# X ↦ (A ∩ X, B ∩ X) from P(E) onto P(A) × P(B) is surjective iff A ∩ B = ∅

The question: for `A, B ⊆ E`, let `f : P(E) → P(A) × P(B)`, `f(X) = (A ∩ X, B ∩ X)`. Show `f` is surjective iff `A ∩ B = ∅`. Stated for sets in any type `E`, with surjectivity written out: every pair `(U, V)` with `U ⊆ A`, `V ⊆ B` is `(A ∩ X, B ∩ X)` for some `X`. If `f` is onto, hit `(A, ∅)`: then `A ⊆ X` and `B ∩ X = ∅`, so `A ∩ B = ∅`. Conversely `X = U ∪ V` works.

Source: https://math.stackexchange.com/questions/1415436
-/

namespace OMA.S_mse_1415436

theorem main : ∀ (E : Type) (A B : Set E), (∀ U V : Set E, U ⊆ A → V ⊆ B → ∃ X : Set E, A ∩ X = U ∧ B ∩ X = V) ↔ A ∩ B = ∅ := by
  sorry

end OMA.S_mse_1415436
