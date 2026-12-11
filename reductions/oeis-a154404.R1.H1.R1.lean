import OMAReductions.R_oeis_a154404_R1
import Mathlib

/-!
# Step `oeis-a154404.R1.H1.R1`: split off the least admissible `n = 5`

`H1` of that reduction is a positivity claim over a finite range:

    ∀ n : ℕ, n ≤ 200 → 4 < n → 0 < a n

The hypotheses `4 < n` and `n ≤ 200` admit the interval `[5, 200]`, whose least element is `5`. The split is by `n = 5` versus
`n ≠ 5`:

* `H1` — `n = 5`: the claim is the single strict inequality `0 < a 5` — one concrete fact about a specific value, at the left
  endpoint of the range.
* `H2` — `n ≠ 5`, so `6 ≤ n ≤ 200`: the remaining range, where positivity must hold throughout — the substantive claim.

**The boundary is read off the admissible set.** `4 < n` alone admits `5` as its least value, and the upper bound `n ≤ 200` does not
affect the minimum, so `n = 5` is the admissible-set least element. Had the lower condition been `4 ≤ n` the boundary would be `4`;
deriving it from the strict inequality rather than assuming is the round-684 rule, and the strictness of `4 < n` is what makes `5`
rather than `4` correct.

**Round 696/721 check:** the conclusion predicate is `0 < a n`. Neither branch's hypotheses mention `a` (they are the two range
bounds and `n = 5`). The split condition `n = 5` fixes the argument but does not give positivity. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 5` and `n = 6`), so no empty branch.

**Why not halve the range.** The interval `[5, 200]` is small enough that its endpoint is the natural cut — halving (rounds 615, 730)
would give two sub-intervals neither of which is distinguished. For a range of 196 elements, the endpoint is where a hand-checkable
instance lives, which is the same reasoning as round 730's `n = 2` at the edge of a huge interval.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a154404_R1`; its `open OMA.S_oeis_a154404` is repeated below
(round 621 — `a` is used unqualified). **Addressability tested, not inferred**: this is a new parent (round 748's per-parent rule),
and the previous candidate this round (`oeis-a259226.R1.H1`) was rejected as unaddressable in 0.47 s, which per that rule says
nothing about this one.

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `n ≤ 200 → 4 < n → 0 < a n` with full lines read (round 731) — note the bounds appear in the order
`n ≤ 200` then `4 < n`, the reverse of ascending order, and that order was preserved.
-/

-- Reduction oeis-a154404.R1.H1.R1 of step oeis-a154404.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a154404_R1_H1_R1

open OMA.S_oeis_a154404

/-- The left endpoint `n = 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 4 < n → n = 5 → 0 < a n

/-- The remaining range `n ≠ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 4 < n → n ≠ 5 → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a154404_R1.H1 := by
  intro h1 h2 n h200 h4
  by_cases h : n = 5
  · exact h1 n h200 h4 h
  · exact h2 n h200 h4 h

end OMA.R_oeis_a154404_R1_H1_R1
