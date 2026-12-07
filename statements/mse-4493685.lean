import Mathlib

/-!
# A homomorphism from a group of prime order is injective or trivial

The question: `φ : G → G′` is a homomorphism and `|G| = p` with `p` prime; show either `φ` is injective or `φ(g) = e` for all `g ∈ G`. `|G|` is `Nat.card G`. `ker φ` is a subgroup of `G`, so its order divides `p`: it is trivial (φ injective) or all of `G` (φ trivial).

Source: https://math.stackexchange.com/questions/4493685
-/

namespace OMA.S_mse_4493685

theorem main : ∀ (G G' : Type) [Group G] [Group G'] (p : ℕ), p.Prime → Nat.card G = p → ∀ φ : G →* G', Function.Injective φ ∨ ∀ g : G, φ g = 1 := by
  sorry

end OMA.S_mse_4493685
