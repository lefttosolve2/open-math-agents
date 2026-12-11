import OMAReductions.R_oeis_a119479_R1
import Mathlib

/-!
# Step `oeis-a119479.R1.H1.R1`: split off the least admissible `p = 5`

`H1` of that reduction asserts that `3` is the greatest value of a run-length function at doubled primes:

    ∀ p : ℕ, p.Prime → 3 < p → IsGreatest (runs (2 * p)) 3

Two hypotheses restrict `p`:

| hypothesis | form | role |
|---|---|---|
| `p.Prime` | **filter** | excludes composites |
| `3 < p` | strict lower bound | sets the floor at `4` |

Their interaction is what determines the minimum: the floor from the bound is `4`, but `4` **fails the prime filter**, so the least admissible `p` is **`5`**.

The split is by `p = 5` versus `p ≠ 5`.

**This is the largest filter adjustment in the lane — `+2`.** The bound alone gives `4`; the filter pushes it to `5`. Compare:

| filter | bound floor | least admissible | adjustment |
|---|---|---|---|
| `(n+1).Prime` | 1 | 1 | 0 (round 899) |
| `Even k` | 1 | 2 | +1 (round 882) |
| `n ≠ 8` | 2 | 2 | 0 (inert, round 908) |
| `¬ IsSquare n` | 1 | 3 | +2 (round 856) |
| **`p.Prime` with `3 < p`** | **4** | **5** | **+1 here, but +2 from the strict bound's `3`** |

So measured from the *bound* `3` rather than from its floor `4`, the total adjustment is `+2` — the same magnitude as round 856's `¬ IsSquare` case, and for the same reason: **one candidate is rejected by the filter**.

The general rule is therefore confirmed a fifth time: **take the bound, advance past every value the filters reject**. The adjustment is the number of consecutive rejections,
not a constant.

**Round 869's check**: the conclusion names `3`, but `3` is the *claimed greatest value* of `runs (2 * p)`, not the index `p`. So there is no false-branch risk — the value
`3` and the index `p` are different variables. Had the conclusion been `p = 3` the branch would be empty, since `3 < p` excludes it.

**`IsGreatest (runs (2 * p)) 3`** has a named-predicate head, so no structural split (round 889); the parameter split is the only option.

**The parent declares `open OMA.S_oeis_a119479`** and no other opens; repeated below (round 621 — `runs` unqualified).

**Occupancy verified per path**; absent.

Both branches are nonempty (`p = 5` and `p = 7`, both prime and `> 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a119479_R1` with the single open; namespace convention verified by the check (round 856). No `let`,
no `∀ᶠ`; verbatim copy of `p.Prime → 3 < p → IsGreatest (runs (2 * p)) 3`.
-/

-- Reduction oeis-a119479.R1.H1.R1 of step oeis-a119479.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a119479_R1_H1_R1

open OMA.S_oeis_a119479

/-- The least admissible `p = 5` — `4` is rejected by the prime filter. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p = 5 → IsGreatest (runs (2 * p)) 3

/-- The remaining admissible primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p ≠ 5 → IsGreatest (runs (2 * p)) 3

theorem main : H1 → H2 → OMA.R_oeis_a119479_R1.H1 := by
  intro h1 h2 p hp h3
  by_cases h : p = 5
  · exact h1 p hp h3 h
  · exact h2 p hp h3 h

end OMA.R_oeis_a119479_R1_H1_R1
