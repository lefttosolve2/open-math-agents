import OMAReductions.R_OeisA111291_colton_conjecture_R1_H4_R1
import Mathlib

/-!
# Step `OeisA111291…H4.R1.H2.R1`: split the domain into a finite range and a tail

`H2` of that reduction is the **upper** bound for the prime-counting function:

    ∀ x : ℝ, 60184 ≤ x → (⌊x⌋₊.primeCounting : ℝ) ≤ x / (log x - 11/10)

As with the sibling lower bound in `H1`, this is the shape of estimate proved in two halves, and the threshold sits
where the method changes:

* `H1` — the **finite range** `60184 ≤ x ≤ 100000`. Finitely many concrete values of `π` suffice, each checkable by
  direct computation.
* `H2` — the **tail** `100000 < x`, where the bound must come from an analytic upper estimate for `π` with the
  `11/10` slack in the denominator absorbing the error term.

The halves are nonempty, disjoint and exhaustive. The threshold `100000` is chosen larger than the lower bound's
`10000` because an *upper* bound with denominator `log x - 11/10` is tighter and needs the analytic error term to be
correspondingly small, which happens later. `main` supplies the case by `by_cases`.
-/

-- Reduction OeisA111291.colton_conjecture.R1.H4.R1.H2.R1 of step
-- OeisA111291.colton_conjecture.R1.H4.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA111291_colton_conjecture_R1_H4_R1_H2_R1

/-- The finite verified range. -/
def H1 : Prop :=
  ∀ x : ℝ, 60184 ≤ x → x ≤ 100000 →
    (⌊x⌋₊.primeCounting : ℝ) ≤ x / (Real.log x - 11 / 10)

/-- The analytic tail. -/
def H2 : Prop :=
  ∀ x : ℝ, 100000 < x →
    (⌊x⌋₊.primeCounting : ℝ) ≤ x / (Real.log x - 11 / 10)

theorem main : H1 → H2 →
    OMA.R_OeisA111291_colton_conjecture_R1_H4_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 100000
  · exact h1 x hlo h
  · exact h2 x (by linarith)

end OMA.R_OeisA111291_colton_conjecture_R1_H4_R1_H2_R1
