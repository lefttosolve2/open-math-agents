import OMAReductions.R_oeis_a392059_R1
import Mathlib

/-!
# Step `oeis-a392059.R1.H2.R1`: split off the least admissible `n = 1`

`H2` of that reduction makes `a n` a lower bound for the whole period set:

    ∀ n : ℕ, 0 < n → ∀ m ∈ {k : ℕ | IsPeriod n k}, (a n) ≤ m

The hypothesis `0 < n` is a legible lower bound with no upper bound, so its least element is `1`. The split is by `n = 1` versus `n ≠ 1`.

**Eighth instance of the strictness rule**: `0 < n` gives `1`, not `0`.

**The opaque predicate constrains a bound variable, not a free one.** `k` in `{k | IsPeriod n k}` is bound by the set-builder (round 841's mechanism),
and `m` is bound by `∀ m ∈ …` (round 840's mechanism). Combined in one statement: the membership quantifier binds `m`, whose type is the set-builder
binding `k`, and both are unavailable. The only free variable is `n`, whose constraint is legible — so the split proceeds on `n`.

This is the first statement in the series carrying **two** of the three binding mechanisms at once, and the rule holds unchanged: split on what is
free. That is a stronger confirmation than three separate single-mechanism cases, because it shows the mechanisms compose without interacting.

**The bound `(a n) ≤ m` has `(a n)` parenthesised on the left**, while round 841's membership had it parenthesised inside the set-builder. Same term,
different position, both reproduced as written.

**Round 825/833's conclusion test:** the conclusion `(a n) ≤ m` mentions no parity and no bound usable as an axis; the axis `n` is a hypothesis
variable, and splitting does not settle the inequality (it fixes `n`, not `m`).

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a392059_R1` with `open OMA.S_oeis_a392059`, repeated below (round 621).
**Addressability needed no test**: round 841 established this parent is addressable via its `H1`, and round 748's per-parent rule classifies `H2` as
well. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction oeis-a392059.R1.H2.R1 of step oeis-a392059.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a392059_R1_H2_R1

open OMA.S_oeis_a392059

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 1 → ∀ m ∈ {k : ℕ | IsPeriod n k}, (a n) ≤ m

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 → ∀ m ∈ {k : ℕ | IsPeriod n k}, (a n) ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a392059_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a392059_R1_H2_R1
