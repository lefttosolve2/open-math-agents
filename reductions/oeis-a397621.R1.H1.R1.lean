import OMAReductions.R_oeis_a397621_R1
import Mathlib

/-!
# Step `oeis-a397621.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction places an expression in a set of recurrence orders:

    ∀ n : ℕ, 0 < n → (2^(n.log2+1)-n) ∈ {L : ℕ | RecurrenceOrder n L}

The hypothesis `0 < n` is a legible lower bound with no upper bound, so its least element is `1` (eleventh instance of the strictness rule).

**The term `(2^(n.log2+1)-n)` is the most cramped subterm the lane has copied**, and every part of it is load-bearing:

* `n.log2` — dot notation, `Nat.log2 n`; writing `n + log2` or `log2 n` bare would not parse the same.
* `^(n.log2+1)` — the exponent is `n.log2 + 1`, **not** `n.log2` alone and not `n^(log2+1)`. The `+1` is inside the exponent.
* `-n` — truncated subtraction applied **outside** the power, so the expression is `(2^(n.log2+1)) - n`, which saturates at `0` when `n` exceeds the
  power.
* **No spaces anywhere** — the parent writes `2^(n.log2+1)-n` as a single run, so there is no visual cue separating the exponent from the subtraction.

That last point is the round-839/844/845 hazard at its worst: a term where omitting parentheses or misreading the scope changes the value completely
(`2^(n.log2)+1-n` versus `2^(n.log2+1)-n` differ for every `n ≥ 2`), with no whitespace or bracket to disambiguate by eye. Reproduced character by
character from the parent's full line.

**The membership's predicate `RecurrenceOrder n L` is opaque**, but per rounds 839–843 it blocks only free variables — and `L` is bound by the
set-builder, so nothing is blocked. The only free variable is `n`, whose constraint is legible.

**Round 825/833's conclusion test**: the conclusion is a membership, not an equation to the axis; the axis `n` is a hypothesis variable and splitting
does not settle the membership.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a397621_R1` with `open OMA.S_oeis_a397621`, repeated below (round 621).
**Addressability tested, not inferred** — a new parent, and round 851 established that batch-testing target names through `oma.sh check` gives
unreliable readings from stale artifacts, so the test is this round's own check on a written file. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim
copy.
-/

-- Reduction oeis-a397621.R1.H1.R1 of step oeis-a397621.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a397621_R1_H1_R1

open OMA.S_oeis_a397621

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 1 → (2^(n.log2+1)-n) ∈ {L : ℕ | RecurrenceOrder n L}

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 → (2^(n.log2+1)-n) ∈ {L : ℕ | RecurrenceOrder n L}

theorem main : H1 → H2 → OMA.R_oeis_a397621_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a397621_R1_H1_R1
