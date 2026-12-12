import Mathlib

/-!
# φ[G] is abelian iff every commutator xyx⁻¹y⁻¹ lies in ker φ

The question (Fraleigh, Exercise 13.50): `φ : G → H` is a group homomorphism; show `φ[G]` is abelian iff `xyx⁻¹y⁻¹ ∈ ker(φ)` for all `x, y ∈ G`. `φ(xyx⁻¹y⁻¹) = φ(x)φ(y)φ(x)⁻¹φ(y)⁻¹`, which is `1` exactly when `φ(x)` and `φ(y)` commute.

Source: https://math.stackexchange.com/questions/4492508
-/

namespace OMA.S_mse_4492508

theorem main : ∀ (G H : Type) [Group G] [Group H] (φ : G →* H), (∀ a ∈ φ.range, ∀ b ∈ φ.range, a * b = b * a) ↔ ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ φ.ker := by
  sorry

end OMA.S_mse_4492508
