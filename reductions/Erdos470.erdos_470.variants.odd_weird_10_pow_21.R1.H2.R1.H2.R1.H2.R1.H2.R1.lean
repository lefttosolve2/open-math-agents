import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step `Erdos470…H2.R1.H2.R1.H2.R1.H2.R1`: split off the least admissible 5-adic valuation `2`

`H2` of that reduction is the complement of round 864's `H1`, bounding the 5-adic valuation from below:

    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 9 → 2 ≤ n.factorization 5 → n.Pseudoperfect

The lower-only bound `2 ≤ n.factorization 5` has least element **`2`**, so the split is by `n.factorization 5 = 2` versus `≠ 2`.

**The complementary pair, completed.**

| | round 864 (`H1`) | round 865 (`H2`) |
|---|---|---|
| bound | `factorization 5 ≤ 1` | `2 ≤ factorization 5` |
| least admissible | `0` | **`2`** |

Together they cover every `n` with `5`-adic valuation in `ℕ`, so the pair partitions the domain. This is round 857's symmetric case: adjacent boundaries (`0` and
`2`) because the halves are comparable in scale — the third such pair in the lane, after 808/859 and 864/865.

**`factorization 5 = 2` means `25 ∣ n` but `125 ∤ n`** — a substantial class, and the first valuation split whose boundary value is greater than `1`. In round 864
the least value `0` coincided with "5 does not divide `n`"; here `2` has no such simple reading, which makes the branch's content less transparent.

**A forced axis again** (round 863/864's pattern, third instance): `n.primeFactors.card = 9` is an equality and supplies nothing, leaving the valuation bound as
the only range-bearing constraint.

**All six hypotheses repeated in both branches.**

Both branches are nonempty (`factorization 5 = 2` and `= 3`), so no empty branch.

**Rules checked before writing:** parent declares the long namespace with **no `open` line** (verified by grep, round 621). Namespace convention verified by the
check (round 856's lesson, seventh consecutive round). **Addressability needed no test**: round 864 established this parent is addressable via its `H1`, and
round 748's per-parent rule classifies `H2` as well — a genuine same-parent case, unlike round 864's cross-parent one. No `let`, no `Finite`/`Infinite`, no
`∀ᶠ`; verbatim copy of the six-hypothesis chain.
-/

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step
-- Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The least admissible 5-adic valuation `2` — `25 ∣ n` but `125 ∤ n`. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 9 → 2 ≤ n.factorization 5 →
    n.factorization 5 = 2 → n.Pseudoperfect

/-- The remaining admissible valuations `≥ 3`. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 9 → 2 ≤ n.factorization 5 →
    n.factorization 5 ≠ 2 → n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hodd hab hdef h3 hcard h2v
  by_cases h : n.factorization 5 = 2
  · exact h1 n hn hodd hab hdef h3 hcard h2v h
  · exact h2 n hn hodd hab hdef h3 hcard h2v h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1_H2_R1
