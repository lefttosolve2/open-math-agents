import Mathlib

/-!
# The order of phi(g) divides the order of g

The question asks for a proof that for a group homomorphism `φ : G → H`, the order of `φ(g)` divides the order of `g`.
Formalized here: `orderOf (φ g) ∣ orderOf g`.

Source: https://math.stackexchange.com/questions/1235898
-/

namespace OMA.S_mse_1235898

theorem main : ∀ (G H : Type) [Group G] [Group H] (φ : G →* H) (g : G), orderOf (φ g) ∣ orderOf g := by
  sorry

end OMA.S_mse_1235898
