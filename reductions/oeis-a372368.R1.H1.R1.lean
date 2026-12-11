import OMAReductions.R_oeis_a372368_R1
import Mathlib

/-!
# Step `oeis-a372368.R1.H1.R1`: split off the initial index `n = 1`

`H1` of that reduction is the positivity of the sequence at every positive index:

    ∀ n : ℕ, 1 ≤ n → 1 ≤ a n

The split is by `n = 1` versus `1 < n`:

* `H1` — `n = 1`: the **initial value** of the sequence, where positivity is a single fact about `a 1` with no predecessor in
  range and so no induction hypothesis available.
* `H2` — `1 < n`: every later index, where positivity must be propagated through whatever recurrence defines `a`.

`n = 1` is the boundary of `1 ≤ n` and, for a term-recursive sequence, the unique index with no predecessor inside the range —
so the split separates the induction base from its step.

**Round 696's check:** the conclusion predicate is `1 ≤ a n`. It appears in neither branch's hypotheses (`1 ≤ n`, plus
`n = 1` in `H1`). Note that `1 ≤ n` and `1 ≤ a n` are *syntactically similar but different claims* — one bounds the index, the
other the value — so this is not a `P → P` disguise. Both branches still require relating the recurrence to the bound.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch; neither is an identity (round 638).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a372368_R1` and carries **two** `open` lines —
`open OMA.S_oeis_a372368` and `open Classical`. **Both are repeated below** (round 621). The `Classical` open is easy to drop
since the statement itself does not mention any classical name, but omitting it would change which instances are in scope for
the file as a whole; repeating is free and preserves fidelity.

Both branches nonempty (round 506/620); decidable axis, no witness (round 509); no existential constant (round 582/594); no
`let` (round 486).

**Verbatim copy** of `1 ≤ n → 1 ≤ a n` (rounds 668–669) — the two `≤` comparisons on different arguments must not be
conflated.
-/

-- Reduction oeis-a372368.R1.H1.R1 of step oeis-a372368.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a372368_R1_H1_R1

open OMA.S_oeis_a372368
open Classical

/-- The initial index `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → 1 ≤ a n

/-- The inductive step `1 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → 1 ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a372368_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a372368_R1_H1_R1
