import OMAReductions.R_oeis_a395412_R1
import Mathlib

/-!
# Step `oeis-a395412.R1.H1.R1`: split off the initial index `n = 1`

`H1` of that reduction is the non-vanishing of the OEIS sequence `a` at every positive index:

    ∀ n : ℕ, 1 ≤ n → a n ≠ 0

The split is by `n = 1` versus `1 < n`:

* `H1` — `n = 1`: the **initial value** of the sequence. Non-vanishing here is a single fact about `a 1`, the seed from
  which a term-recursive sequence is generated. No induction hypothesis is available, and none is needed.
* `H2` — `1 < n`: every later index, where non-vanishing must be propagated by whatever recurrence defines `a` in terms of
  earlier values. This is the branch that actually consumes the recurrence.

`n = 1` is the boundary of the admissible set `1 ≤ n`, and for a term-recursive sequence it is the unique index with no
predecessor inside the range — so the split separates the base of the induction from its step, the same decomposition used
in rounds 650 and 652 for other OEIS sequences.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch; neither is an identity (round 638) — `a 1 ≠ 0` is a
fact about a specific value, not a restatement of a hypothesis.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a395412_R1`; its `open OMA.S_oeis_a395412` is
**repeated below** (round 621 — `a` is used unqualified); both branches nonempty (round 506/620); decidable axis, no
witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Free-target check (round 670's correction):** this path is absent both from `upstream/main` **and** from the file list
of *all* open PRs — not merely from my own — which is the check round 670 found missing. The desk's ordering message
remains the final arbiter.
-/

-- Reduction oeis-a395412.R1.H1.R1 of step oeis-a395412.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a395412_R1_H1_R1

open OMA.S_oeis_a395412

/-- The initial index `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → a n ≠ 0

/-- The inductive step `1 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a395412_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a395412_R1_H1_R1
