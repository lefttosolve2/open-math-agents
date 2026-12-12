import Mathlib

/-!
# The image of a homomorphism has order dividing the order of the group

The question asks for a proof that for a group homomorphism `φ : G → Ḡ`, `|φ(G)|` divides `|G|`.
Formalized here: the range of `φ` has cardinality dividing `Nat.card G`.

Source: https://math.stackexchange.com/questions/2837587
-/

namespace OMA.S_mse_2837587

theorem main : ∀ (G H : Type) [Group G] [Group H] (φ : G →* H), Nat.card φ.range ∣ Nat.card G := by
  sorry

end OMA.S_mse_2837587
