import OMAReductions.R_oeis_a362018_R1
import Mathlib

/-!
# Step `oeis-a362018.R1.H2.R1`: split off the boundary index `k = 328`

`H2` of that reduction asserts that no integer above 327 is a term:

    ∀ k : ℕ, 327 < k → ¬ IsTerm k

The hypothesis `327 < k` makes `k = 328` the smallest admissible index, so the split is by `k = 328` versus `328 < k`:

* `H1` — `k = 328`: the claim is the single negative assertion `¬ IsTerm 328` — one concrete fact about a specific integer.
* `H2` — `328 < k`: the general range, where `¬ IsTerm k` must be argued for every admissible `k` — the substantive claim, and
  the one in which the characterisation of `IsTerm` is actually used.

`k = 328` is the boundary of the admissible set, the one index a uniform-in-`k` argument need not cover. The conclusion is a
single negation with no existential, so the glue is a plain `by_cases`.

**Round 696's check:** the conclusion predicate is `¬ IsTerm k`. Neither branch's hypotheses mention `IsTerm` (they are
`327 < k`, plus `k = 328` in `H1`) — the round-705 strongest case. No `P → P`.

Both branches are nonempty (`k = 328` and `k = 329`), so no empty branch; neither is an identity (round 638).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a362018_R1`; its `open OMA.S_oeis_a362018` is repeated
below (round 621 — `IsTerm` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `327 < k → ¬ IsTerm k` (rounds 668–669).

**Addressability and availability tested, not inferred (rounds 700, 716).**
1. The path was checked against **freshly rebuilt** occupancy lists (27,618 merged, 340 in all open PRs) rather than the stale
   cache that caused round 712's re-proposals and rounds 670/716's collisions.
2. Addressability is left to `oma.sh check` — three consecutive confirmations (rounds 700/701, 716) that the statement shape does
   not predict it.
-/

-- Reduction oeis-a362018.R1.H2.R1 of step oeis-a362018.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a362018_R1_H2_R1

open OMA.S_oeis_a362018

/-- The boundary index `k = 328`. -/
def H1 : Prop :=
  ∀ k : ℕ, 327 < k → k = 328 → ¬ IsTerm k

/-- The general range `328 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 327 < k → k ≠ 328 → ¬ IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a362018_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 328
  · exact h1 k hk h
  · exact h2 k hk h

end OMA.R_oeis_a362018_R1_H2_R1
