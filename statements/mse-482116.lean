import Mathlib

/-!
# Inversion is a homomorphism of G exactly when G is abelian

The question: show that the mapping `x ↦ x⁻¹` of `G` onto `G` is an isomorphism iff `G` is abelian. Inversion is always a bijection of `G`, so the content is that it is a homomorphism, `(ab)⁻¹ = a⁻¹b⁻¹` for all `a, b`, exactly when `G` is abelian. Applying the identity to `b⁻¹, a⁻¹` gives `ab = ba`; conversely `(ab)⁻¹ = b⁻¹a⁻¹ = a⁻¹b⁻¹`.

Source: https://math.stackexchange.com/questions/482116
-/

namespace OMA.S_mse_482116

theorem main : ∀ (G : Type*) [Group G], (∀ a b : G, (a * b)⁻¹ = a⁻¹ * b⁻¹) ↔ ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_482116
