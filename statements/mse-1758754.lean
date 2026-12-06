import Mathlib

/-!
# Two distinct subgroups of prime order intersect trivially

The question: `P, Q ≤ G` both have prime order and `P ≠ Q`; prove `P ∩ Q` is trivial. `|P ∩ Q|` divides the prime `|P|`, so it is `1` or `|P|`. In the second case `P ∩ Q = P`, so `P ≤ Q`; then `|P|` divides the prime `|Q|`, the orders are equal, and `P = Q`.

Source: https://math.stackexchange.com/questions/1758754
-/

namespace OMA.S_mse_1758754

theorem main : ∀ (G : Type) [Group G] (P Q : Subgroup G) (p q : ℕ), p.Prime → q.Prime → P ≠ Q → Nat.card P = p → Nat.card Q = q → P ⊓ Q = ⊥ := by
  sorry

end OMA.S_mse_1758754
