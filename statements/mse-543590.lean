import Mathlib

/-!
# The union map (A, B) ↦ A ∪ B on P(N) × P(N) is onto but not one-to-one

The question asks whether `f(A, B) = A ∪ B` from `P(ℕ) × P(ℕ)` to `P(ℕ)` is one-to-one, onto, both, or neither.
Formalized here: the map `fun p : Set ℕ × Set ℕ => p.1 ∪ p.2` is surjective and not injective.

Source: https://math.stackexchange.com/questions/543590
-/

namespace OMA.S_mse_543590

theorem main : Function.Surjective (fun p : Set ℕ × Set ℕ => p.1 ∪ p.2) ∧ ¬ Function.Injective (fun p : Set ℕ × Set ℕ => p.1 ∪ p.2) := by
  sorry

end OMA.S_mse_543590
