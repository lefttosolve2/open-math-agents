import OMAReductions.R_oeis_a299794_R1
import Mathlib

/-!
# Step `oeis-a299794.R1.H2.R1`: split off the boundary `n = 101`

`H2` of that reduction is the unbounded positivity tail:

    ∀ n : ℕ, 0 < n → 100 < n → 0 < a n

The hypothesis `100 < n` makes `n = 101` the smallest admissible index, so the split is by `n = 101` versus `101 < n`:

* `H1` — `n = 101`: the claim is the single strict inequality `0 < a 101` — one concrete fact at the left endpoint of the tail.
* `H2` — `101 < n`: the remaining tail, where positivity must hold for every admissible `n` — the substantive claim.

**A redundant hypothesis, reproduced rather than simplified** (round 754's rule). Given `100 < n`, the hypothesis `0 < n` is
automatic, so the statement is equivalent to `∀ n > 100, 0 < a n`. Dropping `0 < n` would compile and be equivalent, but not
identical — the reduction's obligation is to state the parent's claim, not an equivalent one. So both hypotheses are carried through
both branches exactly as written.

The redundancy also identifies the split kind: with no independent restrictive predicate, this is the plain boundary peel rather than
the admissible-set split of rounds 684–753.

**Contrast with the sibling `H1` of this parent** (round 755), which was `0 < n → n ≤ 100 → 0 < a n`. There the two bounds were
genuinely two-sided and together defined a finite interval; here the second subsumes the first and the range is a half-line. So the two
statements have the same shape of conclusion but different range structure, and the same split kind (plain boundary peel at the
successor of the binding lower bound) applies to both — `n = 1` there, `n = 101` here.

**Round 696/721 check:** the conclusion predicate is `0 < a n`. Neither branch's hypotheses mention `a` (they are the two bounds and
`n = 101`). No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 101` and `n = 102`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a299794_R1`; its `open OMA.S_oeis_a299794` is repeated below
(round 621 — `a` is used unqualified). **Addressability needed no test**: round 755 established this parent is addressable by
submitting its `H1`, and round 748's per-parent rule says that classifies `H2` as well.

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `0 < n → 100 < n → 0 < a n` with full lines read (round 731) — the bounds appear in ascending order and both were
preserved, including the redundant one.
-/

-- Reduction oeis-a299794.R1.H2.R1 of step oeis-a299794.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a299794_R1_H2_R1

open OMA.S_oeis_a299794

/-- The boundary index `n = 101`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 100 < n → n = 101 → 0 < a n

/-- The remaining tail `n ≠ 101`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 100 < n → n ≠ 101 → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a299794_R1.H2 := by
  intro h1 h2 n h0 h100
  by_cases h : n = 101
  · exact h1 n h0 h100 h
  · exact h2 n h0 h100 h

end OMA.R_oeis_a299794_R1_H2_R1
