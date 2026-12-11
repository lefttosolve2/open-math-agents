import OMAReductions.R_oeis_a360659_R1
import Mathlib

/-!
# Step `oeis-a360659.R1.H1.R1`: split off the least admissible `n = 22`

`H1` of that reduction asserts that every `n ≥ 22` is realised by some initial sign pattern:

    ∀ n : ℕ, 22 ≤ n → ∃ j : ℕ, S (initSigns j) n = a n

The hypothesis `22 ≤ n` is a legible **non-strict** lower bound, so its least element is **`22`** — the bound itself, with no filter on `n`. The split is by `n = 22` versus
`n ≠ 22`.

| step | value |
|---|---|
| bound floor from `22 ≤ n` | `22` |
| filters on `n` | **none** |
| least admissible | **`22`** |

**The first `+0` case with a bound above `1` in the non-strict row** — rounds 924/926/938/939 were all bound `1` or `0`. So the `+0` configuration now spans bound values
`0`, `1`, and `22`, confirming that the adjustment depends on filters and not on the bound's magnitude.

| round | bound | spelling | filters | least |
|---|---|---|---|---|
| 938 | `0 < m` | strict | none | 1 |
| 939 (refused) | `1 ≤ v` | non-strict | none | 1 |
| **940** | **`22 ≤ n`** | **non-strict** | **none** | **22** |

**The `∃ j` is untouched** — both branches retain `∃ j : ℕ, S (initSigns j) n = a n`, with only `n` restricted (round 936's rule).

**`S (initSigns j) n`** is a **two-level application**: `initSigns j` produces a sign pattern, then `S` applied to that pattern and to `n`. Parenthesisation is load-bearing —
`S (initSigns j) n` is `(S (initSigns j)) n`, whereas `S (initSigns j n)` would apply `initSigns` to both arguments. The brackets around `initSigns j` are what
disambiguate.

That is the round-915 nested-application hazard with the nesting on the *first* argument rather than the whole term.

**`a n`** is the sequence at `n`; the equation is `S … n = a n`, both sides functions of `n`.

**No numerals besides the bound** (`22`).

Both branches substantive.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a360659_R1` with one `open`; repeated (round 621 —
`S`, `initSigns`, `a` unqualified). Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set. No `let`, no
`∀ᶠ`; verbatim copy.
-/

-- Reduction oeis-a360659.R1.H1.R1 of step oeis-a360659.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a360659_R1_H1_R1

open OMA.S_oeis_a360659

/-- The least admissible `n = 22`. -/
def H1 : Prop := ∀ n : ℕ, 22 ≤ n → n = 22 → ∃ j : ℕ, S (initSigns j) n = a n

/-- The remaining range `n ≠ 22`. -/
def H2 : Prop := ∀ n : ℕ, 22 ≤ n → n ≠ 22 → ∃ j : ℕ, S (initSigns j) n = a n

theorem main : H1 → H2 → OMA.R_oeis_a360659_R1.H1 := by
  intro h1 h2 n h22
  by_cases h : n = 22
  · exact h1 n h22 h
  · exact h2 n h22 h

end OMA.R_oeis_a360659_R1_H1_R1
