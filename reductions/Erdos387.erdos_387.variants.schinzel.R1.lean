import FormalConjectures.ErdosProblems.«387»

open Filter Erdos387

-- Reduction Erdos387.erdos_387.variants.schinzel.R1
-- Credit: @DiscoCharlie

namespace OMA.R_Erdos387_erdos_387_variants_schinzel_R1

/--
Small-prime covering equivalence for Schinzel's conjecture: for every $k \ge 2$ and every $n$ with
$(n - i) \nmid \binom{n}{k}$ for all $i < k$, necessarily $n \ge k + 2$ and every integer in the
interval $(n - k, n]$ shares a prime factor $p \le k$ with $k!$ (connecting Schinzel's conjecture
to Jacobsthal-type coverings by primes $\le k$).
-/
def H1 : Prop :=
  (∀ᶠ k in atTop, ¬ IsPrimePow k → ∃ n : ℕ, ∀ i < k, ¬ n - i ∣ n.choose k) ↔
  (∀ᶠ k in atTop, ¬ IsPrimePow k →
    ∃ n : ℕ, k + 2 ≤ n ∧ (∀ i < k, ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ (n - i)) ∧
      ∀ i < k, ¬ n - i ∣ n.choose k)

/--
Remaining open Schinzel conjecture with the forced lower bound $n \ge k + 2$ and the
small-prime covering condition on $(n - k, n]$.
-/
def H2 : Prop :=
  ∀ᶠ k in atTop, ¬ IsPrimePow k →
    ∃ n : ℕ, k + 2 ≤ n ∧ (∀ i < k, ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ (n - i)) ∧
      ∀ i < k, ¬ n - i ∣ n.choose k

theorem main : H1 → H2 → type_of% @Erdos387.erdos_387.variants.schinzel :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos387_erdos_387_variants_schinzel_R1
