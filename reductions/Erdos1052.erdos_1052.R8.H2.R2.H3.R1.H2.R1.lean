import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R2_H3_R1
import Mathlib

/-!
# Step `Erdos1052…R8.H2.R2.H3.R1.H2.R1`: split the strengthened valuation bound from the divisibility

`H2` of that reduction ends in a **conclusion-conjunction**: given `n` with the unitary-divisor-sum identity and
`4 ≤ v₂(n)`, both

    6 ≤ v₂(n)   and   2 ^ v₂(n) + 1 ∣ n / 2 ^ v₂(n)

hold, where `v₂(n) = padicValNat 2 n`. Splitting into the two conjuncts gives obligations of genuinely different
kinds:

* `H1` — the **strengthened valuation bound** `6 ≤ v₂(n)`. The hypothesis only supplies `4 ≤ v₂(n)`, so this branch
  must *improve* the bound by two — a genuine arithmetic gain, not a restatement. It is where the unitary-perfect
  identity is mined for information about how many factors of `2` sit in `n`.
* `H2` — the **Fermat-type divisibility** `2^v₂ + 1 ∣ n / 2^v₂`, which relates the odd part of `n` to `2^v₂ + 1`.

Neither implies the other: the divisibility can fail at a given valuation, and a large valuation says nothing about
the odd part. `main` is the pair constructor and uses both halves, so neither hypothesis is decorative.
-/

-- Reduction Erdos1052.erdos_1052.R8.H2.R2.H3.R1.H2.R1 of step
-- Erdos1052.erdos_1052.R8.H2.R2.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R2_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R8_H2_R2 hiding H1 H2 H3 H4 main
open Erdos1052

/-- The strengthened valuation bound. -/
def H1 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    4 ≤ padicValNat 2 n → 6 ≤ padicValNat 2 n

/-- The Fermat-type divisibility for the odd part. -/
def H2 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    4 ≤ padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R8_H2_R2_H3_R1.H2 := by
  intro h1 h2 n hprod h4
  exact ⟨h1 n hprod h4, h2 n hprod h4⟩

end OMA.R_Erdos1052_erdos_1052_R8_H2_R2_H3_R1_H2_R1
