import OMAReductions.R_oeis_a120299_R1
import Mathlib

/-!
# Step `oeis-a120299.R1.H1.R1`: split off the left endpoint `n = 2`

`H1` of that reduction is a pointwise identity over a finite range:

    ∀ n : ℕ, 2 ≤ n → n ≤ 20 → a n = gpf (c n)

The hypotheses `2 ≤ n` and `n ≤ 20` admit the interval `[2, 20]`, whose least element is `2`. The split is by `n = 2` versus
`n ≠ 2`:

* `H1` — `n = 2`: the claim is the single equation `a 2 = gpf (c 2)` — one concrete evaluation of both sides.
* `H2` — `n ≠ 2`, so `3 ≤ n ≤ 20`: the remaining eighteen indices — the substantive claim.

**Round 761's refined rule satisfied.** The conclusion is an equality between two function values, not a disjunction over the
admissible values and not an equality to a bare numeral. So splitting at `n = 2` does not settle `a 2 = gpf (c 2)` — that still has
to be evaluated. No tautological branch.

**The boundary is the lower bound directly.** `2 ≤ n` makes `2` the least admissible value; `n ≤ 20` restricts from above and does
not affect the minimum. So this is the plain boundary peel (rounds 674, 682, 688, 691, 755, 757, 762). Note the lower bound is written
in ascending order here (`2 ≤ n` first), unlike rounds 753 and 758 where the upper bound came first — and reading it in written order
happens to give the right answer this time, which is exactly why the direction-reading rule matters rather than order-reliance.

**Round 696/721 check:** the conclusion predicate is `a n = gpf (c n)`. Neither branch's hypotheses mention `a`, `gpf` or `c` (they are
the two bounds and `n = 2`). The split condition fixes the argument but both sides must still be computed. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a120299_R1`; its `open OMA.S_oeis_a120299` is repeated below
(round 621 — `a`, `gpf` and `c` are all used unqualified). **Addressability tested, not inferred**: a new parent (round 748's
per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `2 ≤ n → n ≤ 20 → a n = gpf (c n)` with full lines read (round 731) — note the right side is a **composition**
`gpf (c n)`, not `gpf n * c n` or similar; the nesting was reproduced exactly.
-/

-- Reduction oeis-a120299.R1.H1.R1 of step oeis-a120299.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a120299_R1_H1_R1

open OMA.S_oeis_a120299

/-- The left endpoint `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 20 → n = 2 → a n = gpf (c n)

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 20 → n ≠ 2 → a n = gpf (c n)

theorem main : H1 → H2 → OMA.R_oeis_a120299_R1.H1 := by
  intro h1 h2 n h2n h20
  by_cases h : n = 2
  · exact h1 n h2n h20 h
  · exact h2 n h2n h20 h

end OMA.R_oeis_a120299_R1_H1_R1
