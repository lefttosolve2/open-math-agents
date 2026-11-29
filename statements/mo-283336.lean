import Mathlib

/-!
# No infinite chain of proper retractions from finite groups
MathOverflow question 283336 asks for an infinite chain of proper retractions
of finitely presented groups. We rule it out in the special case that the
starting group is finite. The statement is generalized to arbitrary finite
sets and retractions: each section is required not to be surjective.

Source: https://mathoverflow.net/questions/283336
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_283336

theorem main : ∀ (A : ℕ → Type) [∀ i, Fintype (A i)]
    (r : ∀ i, A i → A (i+1)) (s : ∀ i, A (i+1) → A i),
    (∀ i x, r i (s i x) = x) → (∀ i, ¬ Function.Surjective (s i)) → False := by sorry

end OMA.S_mo_283336