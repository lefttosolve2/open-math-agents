import Mathlib

/-!
# An automorphism fixing more than half of a finite group is the identity

The question takes a finite group `G` and an automorphism `φ` whose fixed set `A = {g | φ g = g}` has `|A| > |G|/2`, and asks to prove `φ` is the identity.
Formalized here as: if `|G| < 2 |A|` then `φ g = g` for every `g`.

Source: https://math.stackexchange.com/questions/3005414
-/

namespace OMA.S_mse_3005414

theorem main : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (φ : G ≃* G), Nat.card G < 2 * (Finset.univ.filter (fun g => φ g = g)).card → ∀ g, φ g = g := by
  sorry

end OMA.S_mse_3005414
