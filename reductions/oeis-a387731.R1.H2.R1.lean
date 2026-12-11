import OMAReductions.R_oeis_a387731_R1
import Mathlib

/-!
# Step `oeis-a387731.R1.H2.R1`: split off the least admissible `n = 1`

`H2` of that reduction asserts injectivity of the sequence on positive indices:

    ∀ n m, 0 < n → 0 < m → a n = a m → n = m

Two variables carry **independent, absolute, strict** bounds, so either could be the axis:

| variable | bound | least admissible |
|---|---|---|
| `n` | `0 < n` | `1` |
| `m` | `0 < m` | `1` |

The split is on **`n` at `1`**, chosen by round 873's informativeness criterion: the conclusion is `n = m` and `n` is the **left operand**, so splitting on `n` isolates the base
case of the left-hand side of the equality.

| round | two free axes | chosen | criterion |
|---|---|---|---|
| 920 | `i`, `j` | `i` | left operand |
| 922 | `i`, `j` | `i` | left operand |
| 948 | `m`, `n` | `m` | left operand |
| **971** | **`n`, `m`** | **`n`** | **left operand** |

Fourth instance, and the third for exactly this conclusion shape (`x = y`).

**Round 921's false-branch check passes**: the conclusion `n = m` names no numeral, so it cannot name the bound value `1`. The branch asserts "`a 1 = a m` with `m ≥ 1` forces
`m = 1`" — genuine injectivity at the base index.

**The hypothesis `a n = a m`** is an equality between sequence values, not a bound — so it supplies no axis (round 924's "an equation is not a filter").

**Three-level structure**: two outer `∀`s bind `n` and `m`; both are split-eligible because both are bound *outside* anything in the conclusion (round 963's nesting criterion).
The conclusion `n = m` has no quantifiers of its own, so nothing is excluded.

**This parent has had three of its hypotheses reduced**: `H1` at round 926 (`{m | 1 ≤ m ∧ a m = a n}.Infinite` — infinite fibres), `H3` at round 938 (surjectivity onto the
positives), and now `H2` (injectivity). Together they say the sequence is a bijection with infinite fibres, which is the parent's `main` claim decomposed along three axes.

> That is the most thoroughly decomposed parent in the lane — three reductions, each isolating a different property of the same map.

Both branches substantive.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a387731_R1` with **two** `open` lines; both repeated
(round 621). Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a387731.R1.H2.R1 of step oeis-a387731.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a387731_R1_H2_R1

open OMA.S_oeis_a387731
open Classical

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n m, 0 < n → 0 < m → a n = a m → n = 1 → n = m

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n m, 0 < n → 0 < m → a n = a m → n ≠ 1 → n = m

theorem main : H1 → H2 → OMA.R_oeis_a387731_R1.H2 := by
  intro h1 h2 n m hn hm heq
  by_cases h : n = 1
  · exact h1 n m hn hm heq h
  · exact h2 n m hn hm heq h

end OMA.R_oeis_a387731_R1_H2_R1
