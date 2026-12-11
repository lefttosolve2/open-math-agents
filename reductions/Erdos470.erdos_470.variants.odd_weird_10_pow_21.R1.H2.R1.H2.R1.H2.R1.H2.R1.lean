import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step `Erdos470…H2.R1.H2.R1.H2.R1.H2.R1`: split on the exponent of `5`

`H2` of that reduction: an odd abundant number `n < 10^21` whose proper divisors are all deficient, with `3 ∤ n`,
exactly nine distinct prime factors, and at least two factors of `5`, is pseudoperfect.

The conclusion `n.Pseudoperfect` is a single predicate, so the safe axis is a **decidable hypothesis case**. The
hypothesis `2 ≤ n.factorization 5` is pinned but not saturated, so split on its value:

* `H1` — `n.factorization 5 = 2`, exactly two factors of `5`;
* `H2` — `3 ≤ n.factorization 5`, three or more.

These are exhaustive under the given `2 ≤ n.factorization 5` and both are inhabited. The exponent matters for the
argument: a pseudoperfect representation is built from the divisor multiset, and the multiplicity of `5` governs
which subset sums of `5^j · (other factors)` are available — with exactly two factors of `5` the geometric sum
`1 + 5 + 25` is available as a block, whereas with three or more the block structure changes. `main` supplies the
case by `by_cases`.
-/

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step
-- Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Exactly two factors of `5`. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 9 → 2 ≤ n.factorization 5 →
    n.factorization 5 = 2 → n.Pseudoperfect

/-- Three or more factors of `5`. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 9 → 2 ≤ n.factorization 5 →
    3 ≤ n.factorization 5 → n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlt hodd hab hdef h3 hcard h5
  by_cases he : n.factorization 5 = 2
  · exact h1 n hlt hodd hab hdef h3 hcard h5 he
  · exact h2 n hlt hodd hab hdef h3 hcard h5 (by omega)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1_H2_R1
