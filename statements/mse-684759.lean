import Mathlib

/-!
# Symmetric difference makes the power set an abelian group

The question asks for a short proof that `(P(X), Δ)` is a commutative group.
Formalized here: for every type `X`, symmetric difference on `Set X` is associative and commutative, has `∅` as identity
and every set is its own inverse.

Source: https://math.stackexchange.com/questions/684759
-/

namespace OMA.S_mse_684759

theorem main : ∀ (X : Type), (∀ A B C : Set X, symmDiff (symmDiff A B) C = symmDiff A (symmDiff B C)) ∧ (∀ A B : Set X, symmDiff A B = symmDiff B A) ∧ (∀ A : Set X, symmDiff A ∅ = A ∧ symmDiff ∅ A = A) ∧ (∀ A : Set X, symmDiff A A = ∅) := by
  sorry

end OMA.S_mse_684759
