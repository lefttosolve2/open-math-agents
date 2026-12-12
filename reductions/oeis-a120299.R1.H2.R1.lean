import OMAReductions.R_oeis_a120299_R1
import Mathlib

/-!
# Step `oeis-a120299.R1.H2.R1`: split off the boundary `n = 21`

`H2` of that reduction is the unbounded tail of the same identity:

    ∀ n : ℕ, 2 ≤ n → 20 < n → a n = gpf (c n)

The hypothesis `20 < n` makes `n = 21` the smallest admissible index, so the split is by `n = 21` versus `n ≠ 21`:

* `H1` — `n = 21`: the claim is the single equation `a 21 = gpf (c 21)` — one concrete evaluation at the left endpoint of the tail.
* `H2` — `n ≠ 21`, so `n ≥ 22`: the remaining tail — the substantive claim.

**A redundant hypothesis, reproduced** (rounds 754, 760). Given `20 < n`, the hypothesis `2 ≤ n` is automatic, so the statement is
equivalent to `∀ n > 20, a n = gpf (c n)`. Dropping `2 ≤ n` would compile and be equivalent but not identical, so both are carried
through both branches as written.

**Why redundancy matters here specifically, in light of round 760.** That round found a hypothesis (`k ≠ 1`) that was redundant in one
half of a range and essential in the other. The lesson was that redundancy can be branch-local. This parent's `2 ≤ n` is redundant in
*this* statement (`20 < n` implies it) but was **essential** in the sibling `H1` (round 763), where the range was `[2, 20]` and `2 ≤ n`
supplied the lower bound. So the same hypothesis is load-bearing in one sibling and redundant in the other — the cleanest instance yet
of why a per-statement decision is required and a global simplification would be wrong.

**Which bound is binding.** `20 < n` is the lower bound (it excludes small `n`), and `2 ≤ n` is implied by it. So the split point is
the successor of `20`, i.e. `21`. Reading the bounds' *directions* rather than their written order gives the right answer: the second
written hypothesis is the binding one (rounds 753, 758, 763's rule).

**Round 696/721 check:** the conclusion predicate is `a n = gpf (c n)`. Neither branch's hypotheses mention `a`, `gpf` or `c`. No
`P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 21` and `n = 22`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a120299_R1`; its `open OMA.S_oeis_a120299` is repeated below
(round 621 — `a`, `gpf`, `c` unqualified). **Addressability needed no test**: round 763 established this parent is addressable via its
`H1`, and round 748's per-parent rule classifies `H2` as well.

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `2 ≤ n → 20 < n → a n = gpf (c n)` with full lines read (round 731) — the composition `gpf (c n)` was again reproduced
with its exact nesting (round 763's finding), and the redundant `2 ≤ n` was kept.
-/

-- Reduction oeis-a120299.R1.H2.R1 of step oeis-a120299.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a120299_R1_H2_R1

open OMA.S_oeis_a120299

/-- The boundary index `n = 21`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 20 < n → n = 21 → a n = gpf (c n)

/-- The remaining tail `n ≠ 21`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 20 < n → n ≠ 21 → a n = gpf (c n)

theorem main : H1 → H2 → OMA.R_oeis_a120299_R1.H2 := by
  intro h1 h2 n h2n h20
  by_cases h : n = 21
  · exact h1 n h2n h20 h
  · exact h2 n h2n h20 h

end OMA.R_oeis_a120299_R1_H2_R1
