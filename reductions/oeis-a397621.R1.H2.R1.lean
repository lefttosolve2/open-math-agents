import OMAReductions.R_oeis_a397621_R1
import Mathlib

/-!
# Step `oeis-a397621.R1.H2.R1`: split off the least admissible `n = 1`

`H2` of that reduction makes the expression a lower bound for the whole recurrence-order set:

    ∀ n : ℕ, 0 < n → ∀ m ∈ {L : ℕ | RecurrenceOrder n L}, (2^(n.log2+1)-n) ≤ m

The hypothesis `0 < n` is a legible lower bound with no upper bound, so its least element is `1`. The split is by `n = 1` versus `n ≠ 1`.

**The same cramped subterm as round 852, in a new position** — `(2^(n.log2+1)-n)` now appears on the *left of the inequality* rather than inside a
membership. All four hazards of round 852's note apply identically (`n.log2` dot notation, `+1` inside the exponent, `-n` outside the power, no
whitespace), and the whole term was reproduced character by character.

**Two binding mechanisms at once, as in round 842.** `m` is bound by the `∀ m ∈ …` quantifier and its type by the set-builder `{L | …}`. Neither is
available as an axis, and the rule holds unchanged: split on what is free — here `n`.

| round | mechanisms | free variables | axis |
|---|---|---|---|
| 841 | set-builder | `n` | `n` |
| 842 | quantifier + set-builder | `n` | `n` |
| **853** | **quantifier + set-builder** | **`n`** | **`n`** |

**Twelfth instance of the strictness rule**: `0 < n` gives `1`.

**The inequality's direction is `≤`, not `<`** — `(2^(n.log2+1)-n) ≤ m`, so the expression is a lower bound. A `<` would state a different (stronger)
claim, and both compile.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a397621_R1` with `open OMA.S_oeis_a397621`, repeated below (round 621).
**Addressability needed no test**: round 852 established this parent is addressable via its `H1`, and round 748's per-parent rule classifies `H2` as
well. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read.
-/

-- Reduction oeis-a397621.R1.H2.R1 of step oeis-a397621.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a397621_R1_H2_R1

open OMA.S_oeis_a397621

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 1 → ∀ m ∈ {L : ℕ | RecurrenceOrder n L}, (2^(n.log2+1)-n) ≤ m

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 → ∀ m ∈ {L : ℕ | RecurrenceOrder n L}, (2^(n.log2+1)-n) ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a397621_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a397621_R1_H2_R1
