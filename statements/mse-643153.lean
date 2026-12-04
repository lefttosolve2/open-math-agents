import Mathlib

/-!
# A group of order 2p with a normal subgroup of order 2 is cyclic

The question takes a group `G` of order `2p`, `p` an odd prime, with a normal subgroup `H` of order `2`, and asks to show that `G` is cyclic.

Source: https://math.stackexchange.com/questions/643153
-/

namespace OMA.S_mse_643153

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → p ≠ 2 → Nat.card G = 2 * p → ∀ H : Subgroup G, H.Normal → Nat.card H = 2 → IsCyclic G := by
  sorry

end OMA.S_mse_643153
