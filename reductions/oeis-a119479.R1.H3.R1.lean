import OMAReductions.R_oeis_a119479_R1
import Mathlib

/-!
# Step `oeis-a119479.R1.H3.R1`: split off the least admissible `p = 3`

`H3` of that reduction asserts a run-length bound at six times an odd prime:

    ∀ p : ℕ, p.Prime → Odd p → IsGreatest (runs (6 * p)) 5

Both hypotheses are **filters**, and there is **no numeric bound anywhere in the statement**:

| hypothesis | form | effect |
|---|---|---|
| `p.Prime` | filter | excludes `0`, `1`, and composites |
| `Odd p` | filter | excludes `2`, the only even prime |

Their conjunction admits `3, 5, 7, 11, …`, so the least admissible `p` is **`3`** — because `2` is prime but **even**, so the parity filter removes it. The split is by `p = 3`
versus `p ≠ 3`.

**The first target with no numeric bound at all.** Every previous split in this lane derived its boundary from a numeral in the hypotheses (a bound `c ≤ n` or `c < n`, a
derived-quantity bound such as `4 < gcd …`, or a threshold from a filter applied at a small numeral). Here there is nothing to advance *from* — the minimum is where the
filter conjunction first succeeds.

| source of the boundary | rounds |
|---|---|
| numeric lower bound | 830, 846, 858, 863–867, 880, 894–910 |
| derived-quantity bound | 861, 863–865, 913 |
| **filter conjunction only** | **914** |

So the admissible-set rule now has a fourth input mode, and it is the one where "advance past rejected values" is not a metaphor — the enumeration starts at `0` and the
first surviving value is the answer.

**The filters are ordered by strength at the bottom.** `p.Prime` alone would admit `2`; `Odd p` alone would admit `1` and `3`; together they admit `3`. Neither filter
determines the minimum alone, and unlike round 912 the two are **not** redundant — `2` is excluded by exactly one of them.

That is the third interaction outcome recorded:

| round | interaction | outcome |
|---|---|---|
| 908 | exclusion above the floor | inert |
| 912 | exclusion pre-empted by another filter | inert |
| **914** | **filters jointly determine the minimum** | **both necessary** |

**No truncation hazard**: no subtraction appears in the statement, and `6 * p` is total.

**Round 869's check**: the conclusion names `5`, a claimed run-length value, not the index `p` — no false-branch risk (round 911's positional refinement).

**The parent declares `open OMA.S_oeis_a119479`**; repeated below (round 621 — `runs` unqualified).

**Occupancy verified per path**; absent.

Both branches are nonempty (`p = 3` and `p = 5`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a119479_R1` with the single open; namespace convention verified by the check (round 856). No `let`,
no `∀ᶠ`; verbatim copy of `p.Prime → Odd p → IsGreatest (runs (6 * p)) 5`.
-/

-- Reduction oeis-a119479.R1.H3.R1 of step oeis-a119479.R1.H3
-- Credit: @thread3d

namespace OMA.R_oeis_a119479_R1_H3_R1

open OMA.S_oeis_a119479

/-- The least admissible `p = 3` — `2` is prime but even. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p = 3 → IsGreatest (runs (6 * p)) 5

/-- The remaining admissible odd primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 3 → IsGreatest (runs (6 * p)) 5

theorem main : H1 → H2 → OMA.R_oeis_a119479_R1.H3 := by
  intro h1 h2 p hp hod
  by_cases h : p = 3
  · exact h1 p hp hod h
  · exact h2 p hp hod h

end OMA.R_oeis_a119479_R1_H3_R1
