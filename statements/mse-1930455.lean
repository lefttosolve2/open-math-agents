import Mathlib

/-!
# If A is infinite and A lies in a finite union of sets, one of them meets A in an infinite set

The question asks for a proof that if `A ⊆ X = X_1 ∪ ... ∪ X_n` and `A` is infinite, then some `X_k ∩ A`
is infinite.
Formalized here: for sets `X k` indexed by `Fin n` whose union contains the infinite set `A`.

Source: https://math.stackexchange.com/questions/1930455
-/

namespace OMA.S_mse_1930455

theorem main : ∀ (α : Type) (A : Set α) (n : ℕ) (X : Fin n → Set α), A.Infinite → A ⊆ ⋃ k, X k →
    ∃ k, (X k ∩ A).Infinite := by
  sorry

end OMA.S_mse_1930455
