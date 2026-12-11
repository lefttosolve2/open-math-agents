import OMAReductions.R_oeis_a014092_R1
import Mathlib

/-!
# Step `oeis-a014092.R1.H1.R1`: halve the range at `n = 200`

`H1` of that reduction is a parity claim about integers that are not sums of two primes:

    ∀ n : ℕ, n ≤ 400 → n > 2 → IsNotSumOfTwoPrimes n → Odd n

**A parity split is unavailable, and that is the round's main observation.** The obvious axis would be `Odd n` versus `Even n` — but the conclusion
*is* `Odd n`, so the `Odd n` branch would be `… → Odd n → Odd n`, an identity (the round-696 rejection), and the `Even n` branch would have to
derive `Odd n` from `Even n`, which is false. So the natural-looking axis is doubly unusable.

That is the round-761 conflict in its sharpest form: the split condition would make one branch literally its own premise *and* the other branch
false. A conclusion that is itself a parity predicate rules out the parity axis entirely.

**So the range peel is the only option.** `IsNotSumOfTwoPrimes` is opaque — nothing in the statement reveals which `n` satisfy it — and
`2 < n ≤ 400` gives a finite range, so the midpoint `200` is the natural cut:

* `H1` — `3 ≤ n ≤ 200`: the lower half.
* `H2` — `200 < n ≤ 400`: the upper half.

Both branches keep `Odd n` as their conclusion and `IsNotSumOfTwoPrimes n` as an opaque hypothesis.

**Why the midpoint rather than an endpoint.** Round 768's criterion: an endpoint peel is informative when the endpoint is *distinguished*. Here
`n = 3` is the least admissible value but the predicate gives no reason to expect it to be special, and there is no hand-checkable instance at it.
So the honest cut is the one that halves the remaining work — the same reasoning as round 768's `IsTerm` case.

**Round 727–729 / 761 / 778 rules:** not engaged beyond the parity observation above — no existential, no disjunction, no value whose split would
settle the conclusion.

Both branches are nonempty as ranges (`n = 3` and `n = 201`), so the split is sound; if `IsNotSumOfTwoPrimes` has no terms in one half, that
branch's premise is unsatisfiable, which round 747 established is acceptable.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a014092_R1` with `open OMA.S_oeis_a014092`, repeated below (round 621).
**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `n ≤ 400 → n > 2 → IsNotSumOfTwoPrimes n → Odd n` with full
lines read (round 731) — note the bounds are written **upper first** (`n ≤ 400` then `n > 2`), the round-753/758 order trap, and that order was
preserved.
-/

-- Reduction oeis-a014092.R1.H1.R1 of step oeis-a014092.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a014092_R1_H1_R1

open OMA.S_oeis_a014092

/-- The lower half, `3 ≤ n ≤ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → n > 2 → IsNotSumOfTwoPrimes n → Odd n

/-- The upper half, `200 < n ≤ 400`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 400 → 200 < n → n > 2 → IsNotSumOfTwoPrimes n → Odd n

theorem main : H1 → H2 → OMA.R_oeis_a014092_R1.H1 := by
  intro h1 h2 n h400 h2n hns
  by_cases h : n ≤ 200
  · exact h1 n h h2n hns
  · exact h2 n h400 (not_le.mp h) h2n hns

end OMA.R_oeis_a014092_R1_H1_R1
