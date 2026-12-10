import Mathlib

namespace OMA.S_mo_256352

/-- Lagrange's Theorem: for any group `G` and subgroup `H ≤ G`, `Nat.card H * H.index = Nat.card G`. -/
theorem main :
    ∀ (G : Type) [Group G] (H : Subgroup G), Nat.card H * H.index = Nat.card G := by
  sorry

end OMA.S_mo_256352
