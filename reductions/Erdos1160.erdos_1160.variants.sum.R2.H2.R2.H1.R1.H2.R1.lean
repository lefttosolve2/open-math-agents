import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1
import Mathlib

/-!
# Step `Erdos1160…H1.R1.H2.R1`: split higher prime powers into squares and odd powers

`H2` of that reduction is the case of proper prime powers `p^k` (`k ≥ 2`) below `2^m`, with `n` not a power of
two and not itself prime:

    ∀ᶠ m, ∀ n ∈ Ico 1 (2^m), ¬(∃k, n = 2^k) → IsPrimePow n → ¬ n.Prime →
      g n ≤ 2^(m-1) * g (2^(m-2))

A proper prime power `p^k` with `k ≥ 2` is either an **even power** (`k` even, so `n` is a perfect square) or has
**odd exponent** `k ≥ 3`. Splitting on `∃ r, n = r^2` captures exactly that dichotomy without needing to name
the exponent, and the two cases differ in substance:

* `H1` — `n` is a perfect square: `g(p^{2j})` relates to the base `p^j`, so the bound can go through the
  square root;
* `H2` — `n` is not a square, hence `p^k` with `k ≥ 3` odd: no square root is available and the estimate must
  handle the odd exponent directly.

The dichotomy is exhaustive (a square or not), decidable, and both branches are inhabited. `main` supplies the
case by `by_cases`.
-/

-- Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H1.R1.H2.R1 of step
-- Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1_H2_R1

open Filter Finset Erdos1160

/-- The square case: even exponent prime powers. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    IsPrimePow n → ¬ n.Prime → (∃ r : ℕ, n = r ^ 2) →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- The non-square case: odd exponent `k ≥ 3`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    IsPrimePow n → ¬ n.Prime → ¬ (∃ r : ℕ, n = r ^ 2) →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with m hm1 hm2
  intro n hn hnp hpp hprime
  by_cases hsq : ∃ r : ℕ, n = r ^ 2
  · exact hm1 n hn hnp hpp hprime hsq
  · exact hm2 n hn hnp hpp hprime hsq

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1_H2_R1
