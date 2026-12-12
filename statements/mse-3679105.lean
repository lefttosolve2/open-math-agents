import Mathlib

/-!
# A homomorphism from a group of order 1013 to a group of order 55 is trivial

The question asks what can be said about the image of a homomorphism `φ : G → G0` with `|G| = 1013` and
`|G0| = 55`.
Formalized here: `φ` is trivial.

Source: https://math.stackexchange.com/questions/3679105
-/

namespace OMA.S_mse_3679105

theorem main : ∀ (G G0 : Type) [Group G] [Group G0], Nat.card G = 1013 → Nat.card G0 = 55 →
    ∀ φ : G →* G0, ∀ g, φ g = 1 := by
  sorry

end OMA.S_mse_3679105
