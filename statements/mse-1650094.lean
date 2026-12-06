import Mathlib

/-!
# μ(a, b) = ab is a homomorphism G × G → G iff G is abelian

The question: prove that `μ : G × G → G`, `μ(a, b) = ab`, is a homomorphism if and only if `G` is abelian. Stated as: some monoid homomorphism `G × G → G` sends every `(a, b)` to `ab`, iff `G` is abelian. If `μ` is a homomorphism, `ba = μ((1,a)(b,1)) = μ(1,a)μ(b,1) = ab`; if `G` is abelian, `(ac)(bd) = (ab)(cd)`.

Source: https://math.stackexchange.com/questions/1650094
-/

namespace OMA.S_mse_1650094

theorem main : ∀ (G : Type) [Group G], (∃ φ : G × G →* G, ∀ p : G × G, φ p = p.1 * p.2) ↔ ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_1650094
