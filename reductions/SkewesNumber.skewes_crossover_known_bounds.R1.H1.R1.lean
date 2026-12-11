import OMAReductions.R_SkewesNumber_skewes_crossover_known_bounds_R1
import Mathlib

/-!
# Step `SkewesNumber…skewes_crossover_known_bounds.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction asserts the **strict** prime-counting bound across a finite range:

    ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → (Nat.primeCounting n : ℝ) < Real.logIntegral (n : ℝ)

The hypotheses `2 ≤ n` and `n ≤ 10^19` admit the interval `[2, 10^19]`, whose least element is `2`. The split is by `n = 2`
versus `n ≠ 2`:

* `H1` — `n = 2`: the claim is the single numerical inequality `π(2) < li(2)`, i.e. `1 < li(2)` — one concrete fact at the left
  endpoint.
* `H2` — `n ≠ 2`, so `3 ≤ n ≤ 10^19`: the general range, where the strict inequality must hold throughout — the substantive claim.

**Why the endpoint rather than a halving.** The interval has `10^19` elements, so a halving (round 615's shape) would leave two
ranges each far beyond enumeration. `n = 2` is the only point where the conclusion is a numerical fact checkable by hand.

**Relationship to round 730 — verified distinct, not assumed.** That round reduced
`SkewesNumber.skewes_number.variants.no_crossover_below_known_region.R1.H1` with the **non-strict** relation
`≤ Real.logIntegral (n : ℝ)`; this one is `SkewesNumber.skewes_crossover_known_bounds.R1.H1` with the **strict** relation
`< Real.logIntegral (n : ℝ)`. The bodies differ in the relation symbol and live in different parents, so this is new work rather
than a re-filing (round 681's content check). Note the strict form is the stronger statement: it excludes equality at every point
of the range, which the non-strict form permits.

**Round 696/721 check:** the conclusion predicate is `π(n) < li(n)`. Neither branch's hypotheses mention `π` or `li` — they are
range bounds on `n` — so the conclusion is absent with its subject (round 705). The split condition `n = 2` does not yield the
inequality. No `P → P`.

**Existential positions (round 727–729 rule):** no existential at all, so unconstrained.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_SkewesNumber_skewes_crossover_known_bounds_R1`; it has **no
`open` line** (verified, round 621). The identifier is **`Real.logIntegral`** applied to `(n : ℝ)` — confirmed by grepping the
imported source this time rather than discovering it from a compile error, which is the round-730 correction applied pre-emptively.

Both branches nonempty (round 506/620); decidable axis, no witness (round 509); no constant between split and conclusion
(round 727); no `let` (round 486).

**Verbatim copy** of `2 ≤ n → n ≤ 10 ^ 19 → (Nat.primeCounting n : ℝ) < Real.logIntegral (n : ℝ)` (rounds 668–669), and this time
the full statement line was read rather than truncated at a fixed column — round 730's `cut -c1-170` hid the `Real.` prefix.

Warm family: round 730 compiled `SkewesNumber`'s imports, so the build should be substantially under its 23 s.
-/

-- Reduction SkewesNumber.skewes_crossover_known_bounds.R1.H1.R1 of step
-- SkewesNumber.skewes_crossover_known_bounds.R1.H1
-- Credit: @thread3d

namespace OMA.R_SkewesNumber_skewes_crossover_known_bounds_R1_H1_R1

/-- The left endpoint `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → n = 2 → (Nat.primeCounting n : ℝ) < Real.logIntegral (n : ℝ)

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → n ≠ 2 → (Nat.primeCounting n : ℝ) < Real.logIntegral (n : ℝ)

theorem main : H1 → H2 →
    OMA.R_SkewesNumber_skewes_crossover_known_bounds_R1.H1 := by
  intro h1 h2 n hn2 hn19
  by_cases h : n = 2
  · exact h1 n hn2 hn19 h
  · exact h2 n hn2 hn19 h

end OMA.R_SkewesNumber_skewes_crossover_known_bounds_R1_H1_R1
