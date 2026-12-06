import Mathlib

/-!
# If |G| = pq for primes p, q, then |Z(G)| is 1 or pq

The question: `|G| = pq` with `p, q` primes, not necessarily distinct; prove `|Z(G)| = 1` or `pq`. `|Z(G)|` divides `pq`, so it is `1`, `p`, `q` or `pq`. If it is `p` (or `q`), then `G/Z(G)` has prime order, hence is cyclic, so `G` is abelian and `Z(G) = G` has order `pq`.

Source: https://math.stackexchange.com/questions/1859272
-/

namespace OMA.S_mse_1859272

theorem main : ∀ (G : Type) [Group G] (p q : ℕ), p.Prime → q.Prime → Nat.card G = p * q → Nat.card (Subgroup.center G) = 1 ∨ Nat.card (Subgroup.center G) = p * q := by
  sorry

end OMA.S_mse_1859272
