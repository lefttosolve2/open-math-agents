import Mathlib

/-!
# A subgroup of index 2 is normal

The question asks for a proof that a subgroup `N` of a finite group `G` with `|G| = 2|N|` is normal.
Formalized here: for a finite group `G` and subgroup `N` with `Nat.card G = 2 * Nat.card N`, `N` is normal.

Source: https://math.stackexchange.com/questions/560681
-/

namespace OMA.S_mse_560681

theorem main : ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G), Nat.card G = 2 * Nat.card N → N.Normal := by
  sorry

end OMA.S_mse_560681
