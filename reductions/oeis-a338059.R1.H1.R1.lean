import OMAReductions.R_oeis_a338059_R1
import Mathlib

/-!
# Step `oeis-a338059.R1.H1.R1`: split off `n = 1`, the least admissible index

`H1` of that reduction is injectivity of the sequence at positive indices:

    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m

The hypotheses `1 ≤ n` and `1 ≤ m` make `1` the least admissible value for `n`. The split is by `n = 1` versus `n ≠ 1`:

* `H1` — `n = 1`: the claim becomes `a 1 = a m → 1 = m` — that no positive index other than `1` shares the value `a 1`.
* `H2` — `n ≠ 1`, so `2 ≤ n`: the same condition for every index from `2` upward.

**Why the split is on `n`, not on the conclusion.** The conclusion is `n = m`, so splitting on `n = m` would make one branch literally the conclusion
(the round-696 rejection). Splitting on `n = 1` constrains a *variable* while leaving `m` free, so the `n = 1` branch's conclusion becomes `1 = m` —
not settled by the split condition `1 ≤ m`, since many `m` satisfy it.

**The same decomposition as round 774**, on a different family. That round reduced `oeis-a360519.R1.H2` (`∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j`) and
split at `i = 1` for exactly this reason. So the axis transfers: **for an injectivity claim over a positively-indexed domain, split at index `1`** — the
only value whose attainment there is guaranteed, hence the weakest instance of "no value is attained twice."

| round | family | statement | split |
|---|---|---|---|
| 774 | `oeis-a360519` | `1 ≤ i → 1 ≤ j → a i = a j → i = j` | `i = 1` |
| **833** | **`oeis-a338059`** | **`1 ≤ n → 1 ≤ m → a n = a m → n = m`** | **`n = 1`** |

**A branch-locally redundant hypothesis.** In `H1` the hypothesis `1 ≤ n` is implied by `n = 1`; in `H2` it is not implied by `n ≠ 1`. So it is carried
through both branches rather than simplified (rounds 754, 760, 764, 789, 796, 797, 821) — the seventh instance of that pattern.

**Round 825's conclusion test:** the conclusion `n = m` mentions no parity, no primality, no bound. No axis blocked, none suggested. But it *is* the
conclusion itself, which is why the parameter split must avoid it — the check's "nothing blocked" answer would be misleading here if read as "any axis
is fine", since the obvious axis is precisely the forbidden one.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, and the split does not settle `n = m`.

Both branches are nonempty (`n = 1` with `m = 1`; `n = 2` with `m = 2`), so no empty branch.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares
`namespace OMA.R_oeis_a338059_R1` with `open OMA.S_oeis_a338059`, repeated below (round 621 — `a` unqualified). **Addressability tested, not inferred**:
a new parent (round 748's per-parent rule), and the previous candidate this round (`oeis-a290198.R1.H2`) was rejected as unaddressable in 0.42 s, which
per that rule says nothing about this one.

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `1 ≤ n → 1 ≤ m → a n = a m → n = m` with full lines read
(round 731) — the hypothesis order is `n`-bound, `m`-bound, value equation, and that order was preserved.
-/

-- Reduction oeis-a338059.R1.H1.R1 of step oeis-a338059.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a338059_R1_H1_R1

open OMA.S_oeis_a338059

/-- The least admissible `n = 1`, where the conclusion becomes `1 = m`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = 1 → n = m

/-- The remaining indices `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n ≠ 1 → n = m

theorem main : H1 → H2 → OMA.R_oeis_a338059_R1.H1 := by
  intro h1 h2 n m hn hm heq
  by_cases h : n = 1
  · exact h1 n m hn hm heq h
  · exact h2 n m hn hm heq h

end OMA.R_oeis_a338059_R1_H1_R1
