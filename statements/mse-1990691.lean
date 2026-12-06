import Mathlib

/-!
# A homomorphism between finite groups of coprime orders is trivial

The question: `G` and `H` are finite groups with `|G|` and `|H|` coprime; prove every homomorphism `φ : G → H` is trivial. The order of `φ(g)` divides the order of `g`, hence `|G|`, and also divides `|H|`, so it is `1`.

Source: https://math.stackexchange.com/questions/1990691
-/

namespace OMA.S_mse_1990691

theorem main : ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.Coprime (Nat.card G) (Nat.card H) → ∀ φ : G →* H, ∀ g : G, φ g = 1 := by
  sorry

end OMA.S_mse_1990691
