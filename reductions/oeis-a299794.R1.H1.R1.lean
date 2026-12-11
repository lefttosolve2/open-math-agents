import OMAReductions.R_oeis_a299794_R1
import Mathlib

/-!
# Step `oeis-a299794.R1.H1.R1`: split off the left endpoint `n = 1`

`H1` of that reduction is a positivity claim over a finite range:

    ∀ n : ℕ, 0 < n → n ≤ 100 → 0 < a n

The hypotheses `0 < n` and `n ≤ 100` admit the interval `[1, 100]`, whose least element is `1`. The split is by `n = 1` versus
`n ≠ 1`:

* `H1` — `n = 1`: the claim is the single strict inequality `0 < a 1` — one concrete fact about a specific value, at the left endpoint
  of the range.
* `H2` — `n ≠ 1`, so `2 ≤ n ≤ 100`: the remaining range, where positivity must hold throughout — the substantive claim.

**The boundary is the range bound's successor.** `0 < n` makes `1` the least admissible value directly — there is no restrictive
predicate to intersect with it (rounds 684–753), so this is the plain boundary peel. `n = 1` is also the natural place for a hand
check, since the sequence's first value is the most likely to be recorded explicitly.

**Why not halve the range.** The interval has 100 elements. Halving (round 615) would produce two sub-intervals of 50 each, neither
distinguished, and both still requiring the same uniform argument. The endpoint split isolates the one index where a concrete check is
meaningfully different from the general case.

**Round 696/721 check:** the conclusion predicate is `0 < a n`. Neither branch's hypotheses mention `a` (they are the two range bounds
and `n = 1`). The split condition fixes the argument but does not give positivity. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a299794_R1`; its `open OMA.S_oeis_a299794` is repeated below
(round 621 — `a` is used unqualified). **Addressability tested, not inferred**: this is a new parent (round 748's per-parent rule).

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `0 < n → n ≤ 100 → 0 < a n` with full lines read (round 731) — note the two bounds appear in ascending order here,
unlike round 753's parent where they were reversed; the order was preserved as written.
-/

-- Reduction oeis-a299794.R1.H1.R1 of step oeis-a299794.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a299794_R1_H1_R1

open OMA.S_oeis_a299794

/-- The left endpoint `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 100 → n = 1 → 0 < a n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 100 → n ≠ 1 → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a299794_R1.H1 := by
  intro h1 h2 n h0 h100
  by_cases h : n = 1
  · exact h1 n h0 h100 h
  · exact h2 n h0 h100 h

end OMA.R_oeis_a299794_R1_H1_R1
