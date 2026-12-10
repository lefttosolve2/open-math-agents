import OMAReductions.R_oeis_a337648_R1
import Mathlib

/-!
# Step `oeis-a337648.R1.H1.R1`: split off the least admissible prime `p = 373`

`H1` of that reduction asserts membership for all primes above `367`:

    ∀ p : ℕ, p.Prime → 367 < p → InA337648 p

The hypotheses `p.Prime` and `367 < p` admit the primes exceeding `367`, whose least element is **`373`**. The split is by `p = 373`
versus `p ≠ 373`:

* `H1` — `p = 373`: the claim is the single assertion `InA337648 373` — one concrete membership fact at the least admissible prime.
* `H2` — `p ≠ 373`: the remaining primes above `367` — the substantive claim.

**The admissible-set computation is primality-driven.** The numbers `368, 369, 370, 371, 372` all exceed `367`, and each fails
`p.Prime`:

| candidate | factorisation |
|---|---|
| 368 | `2^4 · 23` |
| 369 | `3^2 · 41` |
| 370 | `2 · 5 · 37` |
| 371 | `7 · 53` |
| 372 | `2^2 · 3 · 31` |

so `373` is the first admissible value. This is the first admissible-set computation in the lane where the restrictive predicate is
**primality** rather than a congruence or a divisibility condition — the bound supplies a starting point and the predicate advances it by
six.

**Why `373` is contentful rather than administrative.** It is the left endpoint of the range of primes the statement covers, so the
branch is the smallest prime for which membership is claimed. That is the same structural role as round 753's least admissible composite,
but reached through a different kind of predicate.

**Round 761's check:** the conclusion is `InA337648 p`, an opaque predicate. The split fixes `p` but does not settle `InA337648 373`.
Neither a disjunction over admissible values nor an equality to a numeral. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`p = 373` and `p = 379`, both prime and `> 367`), so no empty branch.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct; the decomposition splits inside
it. Parent declares `namespace OMA.R_oeis_a337648_R1` with `open OMA.S_oeis_a337648`, repeated below (round 621 — `InA337648` is used
unqualified).

**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `p.Prime → 367 < p → InA337648 p` with full lines read (round 731) — the hypothesis order is primality-then-bound, and
that order was preserved.
-/

-- Reduction oeis-a337648.R1.H1.R1 of step oeis-a337648.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a337648_R1_H1_R1

open OMA.S_oeis_a337648

/-- The least admissible prime `p = 373`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 367 < p → p = 373 → InA337648 p

/-- The remaining primes above `367`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 367 < p → p ≠ 373 → InA337648 p

theorem main : H1 → H2 → OMA.R_oeis_a337648_R1.H1 := by
  intro h1 h2 p hp h367
  by_cases h : p = 373
  · exact h1 p hp h367 h
  · exact h2 p hp h367 h

end OMA.R_oeis_a337648_R1_H1_R1
