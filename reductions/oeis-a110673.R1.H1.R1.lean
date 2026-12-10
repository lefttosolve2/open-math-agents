import OMAReductions.R_oeis_a110673_R1
import Mathlib

/-!
# Step `oeis-a110673.R1.H1.R1`: halve the verified range `n ≤ 500`

`H1` of that reduction asserts that the terms of the sequence below 500 are odd:

    ∀ n : ℕ, n ≤ 500 → IsTerm n → Odd n

The hypothesis `n ≤ 500` makes this a **finite verification**, so halving it at 250 splits one computation into two:

* `H1` — `n ≤ 250`: the lower half of the range.
* `H2` — `250 < n ≤ 500`: the upper half.

Both halves are nonempty (`n = 0` and `n = 300` satisfy the range bound), disjoint and exhaustive within `n ≤ 500`, so nothing
is lost and no branch depends on the restrictive hypothesis `IsTerm n` being satisfiable — the split is on the *range*, which
is unconditionally inhabited. That matters: splitting instead on something like `n = 0` would have risked an empty branch,
since whether `0` is a term is not something the hypothesis set settles.

This is the **finite-range halving** shape of round 615: for a statement verified over a bounded interval, the natural
decomposition is into sub-intervals, each a smaller computation of the same kind. It is available here only because a
numeric bound is present.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a110673_R1`; its `open OMA.S_oeis_a110673` is
repeated below (round 621 — `IsTerm` is used unqualified); both branches nonempty (round 506/620); decidable axis, no
witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `n ≤ 500 → IsTerm n → Odd n` (rounds 668–669).

**Free-target check with content deduplication (round 681):** unique statement body.

Selected with round 685's **restrictive-hypothesis filter**, though note the axis chosen here is the *numeric* bound rather
than the restrictive one — because the numeric bound is what makes the statement finite, and a finite range admits an
unconditionally-inhabited split.
-/

-- Reduction oeis-a110673.R1.H1.R1 of step oeis-a110673.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a110673_R1_H1_R1

open OMA.S_oeis_a110673

/-- The lower half of the verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → n ≤ 500 → IsTerm n → Odd n

/-- The upper half of the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 500 → IsTerm n → Odd n

theorem main : H1 → H2 → OMA.R_oeis_a110673_R1.H1 := by
  intro h1 h2 n hn500
  by_cases h : n ≤ 250
  · exact h1 n h hn500
  · exact h2 n (by omega) hn500

end OMA.R_oeis_a110673_R1_H1_R1
