import Mathlib

/-!
# A normal subgroup of order 2 lies in the centre

The question asks to show that a normal subgroup `K` of order 2 in a group `G` lies in the centre of `G` (and then asks for homomorphisms out of `O(3)`).
Formalized here is the first part only: a normal subgroup with `Nat.card K = 2` is contained in `Subgroup.center G`.

Source: https://math.stackexchange.com/questions/267443
-/

namespace OMA.S_mse_267443

theorem main : ∀ (G : Type) [Group G] (K : Subgroup G), K.Normal → Nat.card K = 2 → K ≤ Subgroup.center G := by
  sorry

end OMA.S_mse_267443
