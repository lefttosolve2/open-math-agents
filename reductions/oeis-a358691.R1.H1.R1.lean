import OMAReductions.R_oeis_a358691_R1
import Mathlib

/-!
# Step `oeis-a358691.R1.H1.R1`: split off the left endpoint `n = 1`

`H1` of that reduction verifies a value over a four-element range:

    ∀ n : ℕ, 1 ≤ n → n ≤ 4 → g n 0 = 3

The hypotheses `1 ≤ n` and `n ≤ 4` admit exactly `{1, 2, 3, 4}`, whose least element is `1`. The split is by `n = 1` versus
`n ≠ 1`:

* `H1` — `n = 1`: the claim is the single equation `g 1 0 = 3` — one concrete evaluation.
* `H2` — `n ≠ 1`, so `n ∈ {2, 3, 4}`: the remaining three evaluations.

**Why the endpoint rather than a halving.** The range has only four elements, so a halving into `{1,2}` and `{3,4}` (round 615's
shape) would be equally sound. The endpoint split is preferred because it isolates the *first* evaluation, which is the one a reader
would check by hand and the one most likely to be separately recorded in the sequence's definition — and because with four elements
the distinction between "first" and "the rest" is already the finest division worth making.

**Round 696/721 check:** the conclusion predicate is `g n 0 = 3`. Neither branch's hypotheses contain it (they are the two range
bounds and `n = 1`). The split condition fixes `n` but the equation `g 1 0 = 3` must still be evaluated. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a358691_R1`; its `open OMA.S_oeis_a358691` is repeated below
(round 621 — `g` is used unqualified). **Addressability tested, not inferred**: this is a new parent (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `1 ≤ n → n ≤ 4 → g n 0 = 3` with full lines read (round 731) — note `g` takes **two** arguments, `n` and `0`, and the
second is the literal `0`; both were reproduced, since writing `g n` alone would not elaborate.

**A note on the whole statement's shape.** The parent is `(∀ n, 1 ≤ n → n ≤ 4 → g n 0 = 3)` — a single conjunct in parentheses,
which is the finitary part of a larger claim. So this reduction decomposes the *finite verification* half of the family's statement,
leaving whatever infinite half exists to its sibling hypotheses.
-/

-- Reduction oeis-a358691.R1.H1.R1 of step oeis-a358691.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a358691_R1_H1_R1

open OMA.S_oeis_a358691

/-- The left endpoint `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 4 → n = 1 → g n 0 = 3

/-- The remaining values `n ∈ {2, 3, 4}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 4 → n ≠ 1 → g n 0 = 3

theorem main : H1 → H2 → OMA.R_oeis_a358691_R1.H1 := by
  intro h1 h2 n h1n h4
  by_cases h : n = 1
  · exact h1 n h1n h4 h
  · exact h2 n h1n h4 h

end OMA.R_oeis_a358691_R1_H1_R1
