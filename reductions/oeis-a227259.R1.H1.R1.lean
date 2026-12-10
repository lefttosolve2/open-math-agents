import OMAReductions.R_oeis_a227259_R1
import Mathlib

/-!
# Step `oeis-a227259.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction identifies two counting sequences:

    ∀ n : ℕ, 1 ≤ n → arrayCount n = ternaryCount n

The hypothesis `1 ≤ n` is a **legible lower bound with no upper bound**, so its least element is `1`. The split is by `n = 1` versus `n ≠ 1`.

**Round 830's legibility rule**: legible lower bound → cut at the bound. No computation needed; `1` is read directly off `1 ≤ n`.

**Both functions are opaque**, and per rounds 839–842's rule this blocks only variables that remain **free**. Here the conclusion is
`arrayCount n = ternaryCount n` — both sides are applications to the same free variable `n`, with no bound variable anywhere in the statement. So
there is nothing for the illegibility to block: `n` is free and its constraint `1 ≤ n` is legible.

That is a useful limiting case for the series. Rounds 839–842 all had an opaque predicate *constraining* something; here the opacity is in the
functions being compared, which constrains nothing. The rule still gives the same answer — split on `n` — but for the trivial reason that `n` is the
only variable there is.

| round | opaque element | what it blocks |
|---|---|---|
| 839 | predicate, variable supplied | `b` |
| 840 | predicate, variable quantified | `m` |
| 841 | predicate, variable set-bound | `k` |
| 842 | two of the above | both |
| **843** | **functions applied to the free variable** | **nothing** |

**Round 825/833's conclusion test**: the conclusion is an equation between two function values, not an equation to a literal and not the axis itself.
The axis `n` is a hypothesis variable; splitting fixes `n` but both sides must still be evaluated.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent wrapped in outer parentheses; `namespace OMA.R_oeis_a227259_R1` with `open OMA.S_oeis_a227259` repeated
(round 621 — `arrayCount` and `ternaryCount` unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No
`let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `1 ≤ n → arrayCount n = ternaryCount n`.
-/

-- Reduction oeis-a227259.R1.H1.R1 of step oeis-a227259.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a227259_R1_H1_R1

open OMA.S_oeis_a227259

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → arrayCount n = ternaryCount n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → arrayCount n = ternaryCount n

theorem main : H1 → H2 → OMA.R_oeis_a227259_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a227259_R1_H1_R1
