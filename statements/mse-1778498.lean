import Mathlib

/-!
# If |H| = 33 and |K| = 77, then H ∩ K is abelian

The question: `G` is a finite group, `H ≤ G` has order `33` and `K ≤ G` has order `77`; show `H ∩ K` is an abelian subgroup. Finiteness of `G` is not needed. `|H ∩ K|` divides `gcd(33, 77) = 11`, so it is `1` or the prime `11`, and a group of prime order is cyclic.

Source: https://math.stackexchange.com/questions/1778498
-/

namespace OMA.S_mse_1778498

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G), Nat.card H = 33 → Nat.card K = 77 → ∀ a ∈ H ⊓ K, ∀ b ∈ H ⊓ K, a * b = b * a := by
  sorry

end OMA.S_mse_1778498
