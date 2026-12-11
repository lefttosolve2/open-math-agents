import Mathlib

/-!
# If |H| is prime, then H ⊆ K or H ∩ K = {1}

The question: if `H`, `K` are subgroups of a group `G` and `|H|` is a prime number, show that either `H ⊆ K` or `H ∩ K = {1}`. The order of `H ∩ K` divides the prime `|H|`, so it is `1` (then `H ∩ K` is trivial) or `|H|` (then `H ∩ K = H`, so `H ⊆ K`).

Source: https://math.stackexchange.com/questions/2670182
-/

namespace OMA.S_mse_2670182

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G), (Nat.card H).Prime → H ≤ K ∨ H ⊓ K = ⊥ := by
  sorry

end OMA.S_mse_2670182
