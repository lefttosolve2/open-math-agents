import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1
import Mathlib

/-!
# Step `Erdos1052…R9.H2.R2.H3.R1.H2.R1`: split the counting bounds from the divisibility

`H2` of that reduction ends in a **three-way conclusion-conjunction**: given the unitary-divisor-sum identity and
`5 ≤ v₂(n)`, all of

    5 ≤ n.primeFactors.card
    2 ^ v₂(n) + 1 ∣ n / 2 ^ v₂(n)
    (n.primeFactors.erase 2).card ≤ v₂(n) + 1

hold, where `v₂(n) = padicValNat 2 n`. The split groups them by kind:

* `H1` — the **two counting bounds**: at least five distinct prime factors, and the number of *odd* prime factors is
  at most `v₂(n) + 1`. Both are cardinality statements about `n.primeFactors`.
* `H2` — the **Fermat-type divisibility** `2^v₂ + 1 ∣ n / 2^v₂`, an arithmetic statement about the odd part.

The grouping is by cardinality versus divisibility, which are proved by different means. Note that none of the three
conjuncts restates the hypothesis `5 ≤ v₂(n)`: the first concerns `primeFactors.card`, the third the *odd* factors
only, and the second is a divisibility — so no branch is decorative (the round-485 defect is avoided).

`main` conjoins the grouped hypothesis with the divisibility, in the original order.
-/

-- Reduction Erdos1052.erdos_1052.R9.H2.R2.H3.R1.H2.R1 of step
-- Erdos1052.erdos_1052.R9.H2.R2.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R9_H2_R2 hiding H1 H2 H3 H4 main
open Erdos1052

/-- The two cardinality bounds. -/
def H1 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    5 ≤ padicValNat 2 n → 5 ≤ n.primeFactors.card ∧ (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

/-- The Fermat-type divisibility for the odd part. -/
def H2 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    5 ≤ padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1.H2 := by
  intro h1 h2 n hprod h5
  obtain ⟨hc, ho⟩ := h1 n hprod h5
  exact ⟨hc, h2 n hprod h5, ho⟩

end OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1_H2_R1
