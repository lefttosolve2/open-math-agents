import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1
import Mathlib

/-!
# Step `SkewesNumber…no_crossover_below_known_region.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction asserts that the prime-counting function stays below the logarithmic integral across a **finite** range:

    ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → (Nat.primeCounting n : ℝ) ≤ Real.logIntegral (n : ℝ)

The hypotheses `2 ≤ n` and `n ≤ 10^19` admit the interval `[2, 10^19]`, whose least element is `2`. The split is by `n = 2`
versus `n ≠ 2`:

* `H1` — `n = 2`: the claim is the single numerical inequality `π(2) ≤ li(2)`, i.e. `1 ≤ li(2)` — one concrete fact at the left
  endpoint of the interval.
* `H2` — `n ≠ 2`, so `3 ≤ n ≤ 10^19`: the general range, where the inequality must hold for every admissible `n` — the
  substantive claim, and the one a computation over the interval would establish.

**Why the endpoint rather than an interior split.** The interval is finite but enormous (`10^19` elements), so halving it (the
round-615 shape) would produce two ranges each still far beyond anything enumerable. What distinguishes `n = 2` is that it is the
*only* endpoint where the conclusion is a hand-checkable numerical fact; every other `n` in the range requires the same
machine-checked argument. So the natural decomposition is "the left endpoint, verified by hand" plus "everything else".

**Round 696/721 check:** the conclusion predicate is `π(n) ≤ li(n)`. Neither branch's hypotheses mention `π` or `li` — they are
range bounds on `n` — so the conclusion is absent together with its subject (round 705's strongest case). The split condition
`n = 2` does not yield the inequality either. No `P → P`.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Positions of existentials (round 727–729 rule):** the statement contains **no existential at all**, so the rule is vacuously
satisfied and the split is unconstrained by constant combination.

**Rules checked before writing:** parent declares
`namespace OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1`; it has **no `open` line** (verified,
round 621) and `Nat.primeCounting`/`logIntegral` are used at their accessible names. Both branches nonempty (round 506/620);
decidable axis, no witness (round 509); no constant between split and conclusion (round 727); no `let` (round 486).

**Verbatim copy** of `2 ≤ n → n ≤ 10 ^ 19 → (Nat.primeCounting n : ℝ) ≤ Real.logIntegral (n : ℝ)` (rounds 668–669) — the two-sided range and
the real cast `(Nat.primeCounting n : ℝ)` were reproduced exactly; note the exponent is `10 ^ 19` in `ℕ`, not a real.

Family chosen per round 724's mitigation: `SkewesNumber` has 8 files upstream and this **variant** is untouched by me.
-/

-- Reduction SkewesNumber.skewes_number.variants.no_crossover_below_known_region.R1.H1.R1 of step
-- SkewesNumber.skewes_number.variants.no_crossover_below_known_region.R1.H1
-- Credit: @thread3d

namespace OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R1

/-- The left endpoint `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → n = 2 → (Nat.primeCounting n : ℝ) ≤ Real.logIntegral (n : ℝ)

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → n ≠ 2 → (Nat.primeCounting n : ℝ) ≤ Real.logIntegral (n : ℝ)

theorem main : H1 → H2 →
    OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1.H1 := by
  intro h1 h2 n hn2 hn19
  by_cases h : n = 2
  · exact h1 n hn2 hn19 h
  · exact h2 n hn2 hn19 h

end OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R1
