import OMAReductions.R_oeis_a302249_R1
import Mathlib

/-!
# Step `oeis-a302249.R1.H2.R1`: split the value range at `a n ≤ 1`

`H2` of that reduction bounds the odd values of the sequence:

    ∀ n, 1 ≤ n → Odd (a n) → a n ≤ 63

Both the hypothesis and the conclusion are statements about the **value** `a n`, not about the index, so the natural axis is
on that value rather than on `n`:

* `H1` — `a n ≤ 1`: combined with `Odd (a n)` this forces `a n = 1` (the only odd natural at most 1), so the bound
  `a n ≤ 63` is satisfied with an enormous margin. The branch is a genuine small-case computation — `Odd` plus the bound
  pins the value uniquely — not a tautology.
* `H2` — `1 < a n`: the value is an odd natural at least `3`, and the claim is that it never reaches beyond `63`. This is
  the substantive range, where the bound does real work.

**Why the axis is on the value, not the index.** The statement quantifies over `n` only to reach `a n`; nothing about `n`
itself is constrained beyond `1 ≤ n`. Splitting on `n` (say at `n = 1`) would cut the *index* axis while leaving the value
structure — which is where both hypothesis and conclusion live — untouched. Splitting on `a n` cuts the axis the statement
actually reasons about.

**Round 696's check applied:** neither branch is `P → P`. `H1` has hypothesis `Odd (a n) ∧ a n ≤ 1` and conclusion
`a n ≤ 63`, which requires the deduction `Odd m ∧ m ≤ 1 ⊢ m ≤ 63`; `H2` has hypothesis `Odd (a n) ∧ 1 < a n` and the same
conclusion with no short-circuit. The conclusion predicate (`≤ 63`) appears in neither hypothesis.

Both branches are inhabited as value-ranges (`a n = 1` and `a n = 3` are both odd naturals), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a302249_R1`; its `open OMA.S_oeis_a302249` is
repeated below (round 621 — `a` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `1 ≤ n → Odd (a n) → a n ≤ 63` (rounds 668–669). The split on `a n ≤ 1` is decided by classical
`by_cases`, which needs no `omega` on an `ℕ∞` invariant (rounds 664–667) — all quantities here are `ℕ`.
-/

-- Reduction oeis-a302249.R1.H2.R1 of step oeis-a302249.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a302249_R1_H2_R1

open OMA.S_oeis_a302249

/-- The small-value case `a n ≤ 1`, where oddness forces `a n = 1`. -/
def H1 : Prop :=
  ∀ n, 1 ≤ n → Odd (a n) → a n ≤ 1 → a n ≤ 63

/-- The substantive value range `1 < a n`. -/
def H2 : Prop :=
  ∀ n, 1 ≤ n → Odd (a n) → 1 < a n → a n ≤ 63

theorem main : H1 → H2 → OMA.R_oeis_a302249_R1.H2 := by
  intro h1 h2 n hn hod
  by_cases h : a n ≤ 1
  · exact h1 n hn hod h
  · exact h2 n hn hod (not_le.mp h)

end OMA.R_oeis_a302249_R1_H2_R1
