import Mathlib

/-!
# Murray–von Neumann equivalence from two unitary conjugacies

https://mathoverflow.net/a/307660

The answer proves that the two-piece unitary relation in the question implies
Murray–von Neumann equivalence. For these orthogonal pieces the construction
uses only the operations of a unital star ring.
-/

namespace OMA.S_mo_304233

theorem main : ∀ (A : Type) [Ring A] [StarRing A] (e₁ e₂ f₁ f₂ u₁ u₂ : A),
    IsStarProjection e₁ → IsStarProjection e₂ → IsStarProjection f₁ → IsStarProjection f₂ →
    e₁ * e₂ = 0 → f₁ * f₂ = 0 →
    u₁ ∈ unitary A → u₂ ∈ unitary A →
    star u₁ * e₁ * u₁ = f₁ → star u₂ * e₂ * u₂ = f₂ →
    ∃ v : A, star v * v = e₁ + e₂ ∧ v * star v = f₁ + f₂ := by
  sorry

end OMA.S_mo_304233
