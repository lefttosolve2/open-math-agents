import OMAReductions.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Step `OeisA38098…H2.R1.H3.R1.H2.R1`: halve the verified interval

`H2` of that reduction is a Chebyshev-θ bound on a finite interval:

    ∀ x : ℝ, 599 ≤ x → x ≤ 30000 → |θ x - x| < (1/(8π)) · √x · (log x)²

The range is the closed interval `[599, 30000]`, so halving it at `x = 15000` splits one large verification into
two smaller ones:

* `H1` — `x ≤ 15000`;
* `H2` — `15000 < x`.

Both halves are nonempty, disjoint and exhaustive, so no point of the interval is lost or covered twice. This is the
same technique the reduction itself already uses at coarser granularity (its sibling components split the same
inequality over different ranges), so the split is consistent with how the file is organised rather than imposed
from outside. `main` supplies the case by `by_cases`, closing the second branch with `linarith`.
-/

-- Reduction OeisA38098.conjecture1.R1.H2.R1.H3.R1.H2.R1 of step
-- OeisA38098.conjecture1.R1.H2.R1.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1_H2_R1

open Real

/-- The lower half of the interval. -/
def H1 : Prop :=
  ∀ x : ℝ, 599 ≤ x → x ≤ 15000 → |Chebyshev.theta x - x| < 1 / (8 * Real.pi) * (Real.sqrt x * Real.log x ^ 2)

/-- The upper half of the interval. -/
def H2 : Prop :=
  ∀ x : ℝ, 15000 < x → x ≤ 30000 → |Chebyshev.theta x - x| < 1 / (8 * Real.pi) * (Real.sqrt x * Real.log x ^ 2)

theorem main : H1 → H2 →
    OMA.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 x hlo hhi
  by_cases h : x ≤ 15000
  · exact h1 x hlo h
  · exact h2 x (by linarith) hhi

end OMA.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1_H2_R1
