import Mathlib

/-!
# A normal subgroup of order coprime to its index is characteristic

The question takes a normal subgroup `N` of a group `G` with `|N|` and `|G/N|` relatively prime, and asks to show that `N` is characteristic.
Formalized here for a finite group, with `|G/N|` written as `N.index`.

Source: https://math.stackexchange.com/questions/3159184
-/

namespace OMA.S_mse_3159184

theorem main : ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G), N.Normal → Nat.Coprime (Nat.card N) N.index → N.Characteristic := by
  sorry

end OMA.S_mse_3159184
