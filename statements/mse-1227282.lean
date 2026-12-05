import Mathlib

/-!
# Induction principle for subsets of the naturals

The question (Jech, Ex. 1.9) asks to show that a subset `A ⊆ ℕ` containing `0` and closed under successor is all of `ℕ`.
Formalized here: for `A : Set ℕ` with `0 ∈ A` and `n ∈ A → n + 1 ∈ A`, `A = Set.univ`.

Source: https://math.stackexchange.com/questions/1227282
-/

namespace OMA.S_mse_1227282

theorem main : ∀ A : Set ℕ, 0 ∈ A → (∀ n ∈ A, n + 1 ∈ A) → A = Set.univ := by
  sorry

end OMA.S_mse_1227282
