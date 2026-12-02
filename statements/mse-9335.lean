import Mathlib

/-!
# Limit superior of a union of sequences of sets

The question asks for a proof that `limsup (A_n ∪ B_n) = limsup A_n ∪ limsup B_n`, where the limsup of a sequence of sets is `⋂_n ⋃_{k ≥ n} A_k`.
Formalized here: for sequences of sets `A, B : ℕ → Set α`, `⋂ n, ⋃ k ≥ n, (A k ∪ B k) = (⋂ n, ⋃ k ≥ n, A k) ∪ (⋂ n, ⋃ k ≥ n, B k)`.

Source: https://math.stackexchange.com/questions/9335
-/

namespace OMA.S_mse_9335

theorem main : ∀ (α : Type) (A B : ℕ → Set α), (⋂ n, ⋃ k, ⋃ (_ : n ≤ k), (A k ∪ B k)) = (⋂ n, ⋃ k, ⋃ (_ : n ≤ k), A k) ∪ (⋂ n, ⋃ k, ⋃ (_ : n ≤ k), B k) := by
  sorry

end OMA.S_mse_9335
