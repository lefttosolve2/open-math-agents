import OMAReductions.R_oeis_a238268_R1
import Mathlib

/-!
# Step `oeis-a238268.R1.H1.R1`: split off the least admissible `n = 4`

`H1` of that reduction asserts every `n` in `[4, 300]` is a sum of two `PP` numbers:

    ∀ n : ℕ, n ≤ 300 → 4 ≤ n → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b

Two hypotheses bound `n`, but only the **lower** one participates in the minimum:

| hypothesis | kind | effect on least element |
|---|---|---|
| `n ≤ 300` | **upper** bound | none |
| `4 ≤ n` | **lower** bound, non-strict | **sets the floor at `4`** |

So the least admissible `n` is **`4`**, and the split is by `n = 4` versus `n ≠ 4`.

**An upper bound never moves the least element** — the rule needs a *least* admissible value, and an upper bound can only remove large values. That is why rounds 857/862/864's upper-only cases gave least element `0`: with no lower bound, the floor is `0`
regardless of the ceiling.

> So in a two-sided range the lower bound is always the binding one, and its strictness is what determines any adjustment. The upper bound's role is to make the range
> **finite**, not to locate the boundary.

| round | lower | upper | least | note |
|---|---|---|---|---|
| 867 | `256 ≤ r` | `r < 300` | 256 | non-strict lower |
| 880 | `444 < n` | `n < 4354` | 445 | strict lower |
| 894 | `1 ≤ n` | `n ≤ 22` | 1 | non-strict |
| **949** | **`4 ≤ n`** | **`n ≤ 300`** | **4** | **lower listed second** |

Note the hypothesis **order is reversed** here — the upper bound is written *before* the lower one, unlike every previous two-sided case. That is a small but real copy hazard: the
statements read as if `n ≤ 300` were the constraint of interest.

**Round 921's false-branch check passes**: the conclusion `∃ a b, PP a ∧ PP b ∧ n = a + b` names no numeral.

**The `∃ a b` is untouched** — both branches retain it with only `n` restricted (round 936's rule).

**`PP a ∧ PP b ∧ n = a + b`** is the witness property — a two-fold conjunction inside the existential, not a conclusion-head conjunction. `PP` is a named predicate, reproduced
unqualified under the parent's `open`.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a238268_R1` with one `open`; repeated (round 621), negative form checked (round 942). Namespace
convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction oeis-a238268.R1.H1.R1 of step oeis-a238268.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a238268_R1_H1_R1

open OMA.S_oeis_a238268

/-- The least admissible `n = 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 4 ≤ n → n = 4 → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b

/-- The remaining range `n ≠ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 4 ≤ n → n ≠ 4 → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b

theorem main : H1 → H2 → OMA.R_oeis_a238268_R1.H1 := by
  intro h1 h2 n h300 h4
  by_cases h : n = 4
  · exact h1 n h300 h4 h
  · exact h2 n h300 h4 h

end OMA.R_oeis_a238268_R1_H1_R1
