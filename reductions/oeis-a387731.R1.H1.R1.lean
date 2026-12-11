import OMAReductions.R_oeis_a387731_R1
import Mathlib

/-!
# Step `oeis-a387731.R1.H1.R1`: split off the initial value `n = 1`

`H1` of that reduction is the positivity claim for the OEIS sequence `a`:

    ∀ n, 0 < n → 0 < a n

The split is by `n = 1` versus `n > 1`:

* `H1` — `n = 1`: the **initial value** of the sequence. Positivity here is a single concrete fact about `a 1`, the
  seed from which a term-recursive sequence is generated; no induction hypothesis is available (or needed).
* `H2` — `1 < n`: every subsequent index, where positivity must be propagated by the recurrence. This is the branch
  that actually consumes whatever relation defines `a` in terms of earlier values.

`n = 1` is the boundary of the admissible set `0 < n`, and for a sequence defined by a recurrence it is also the unique
index with no predecessor — so the split separates the base of the induction from its step, which is the natural
decomposition of a `∀ n > 0` statement about a recursive sequence.

Both branches are nonempty (`n = 1` and `n = 2`), so there is no empty branch, and neither is an identity: even `a 1 > 0`
is a fact about a specific value, not a restatement of a hypothesis.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a387731_R1` (round 619); its
`open OMA.S_oeis_a387731` is repeated below (round 621); both branches inhabited (round 506/620); the axis is decidable
and involves no existential witness (round 509).

Shallow node (depth 1) selected using round 649's depth lever, from 141 shallow candidates found this round across all
families — the scan now filters on **depth** as well as warmth, which is the cheapest combination available.
-/

-- Reduction oeis-a387731.R1.H1.R1 of step oeis-a387731.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a387731_R1_H1_R1

open OMA.S_oeis_a387731

/-- The initial value `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 1 → 0 < a n

/-- The inductive step `1 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a387731_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a387731_R1_H1_R1
