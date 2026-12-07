import Mathlib

/-!
# If Z(G) = 1, then Z(Aut G) = 1

The question: show that if `Z(G) = 1` then `Z(Aut(G)) = 1`. Trivial centre is stated as: an element commuting with everything is `1`. If `φ` commutes with every inner automorphism, `φ(g)φ(y)φ(g)⁻¹ = gφ(y)g⁻¹` for all `y`; since `φ` is onto, `g⁻¹φ(g)` is central, so `φ(g) = g`.

Source: https://math.stackexchange.com/questions/352299
-/

namespace OMA.S_mse_352299

theorem main : ∀ (G : Type) [Group G], (∀ z : G, (∀ g : G, z * g = g * z) → z = 1) → ∀ φ : MulAut G, (∀ ψ : MulAut G, φ * ψ = ψ * φ) → φ = 1 := by
  sorry

end OMA.S_mse_352299
