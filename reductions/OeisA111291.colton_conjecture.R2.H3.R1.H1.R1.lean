import OMAReductions.R_OeisA111291_colton_conjecture_R2_H3_R1
import Mathlib

/-!
# Step `OeisA111291…R2.H3.R1.H1.R1`: split the domain into a finite range and a tail

`H1` of that reduction is a lower bound for the prime-counting function:

    ∀ x : ℝ, 5393 ≤ x → x / (log x - 1) ≤ (⌊x⌋₊.primeCounting : ℝ)

This is the shape of estimate proved in two halves, and the split point is where the **method** changes rather than
where it is convenient:

* `H1` — the finite range `5393 ≤ x ≤ 10000`: finitely many concrete values of `π` suffice, each checkable by direct
  computation;
* `H2` — the tail `10000 < x`: no finite check is possible, and the bound must come from an analytic lower estimate
  for `π` (Rosser–Schoenfeld type, whose verification thresholds are exactly of this form).

The halves are nonempty, disjoint and exhaustive; `main` supplies the case by `by_cases`.

The same split was applied to the sibling lower bound in `OeisA111291…R1.H4.R1` (round 578); this is a **separate**
parent file, and the split is recorded again here because the two reductions are independent contributions even
though the statements coincide.
-/

-- Reduction OeisA111291.colton_conjecture.R2.H3.R1.H1.R1 of step
-- OeisA111291.colton_conjecture.R2.H3.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA111291_colton_conjecture_R2_H3_R1_H1_R1

/-- The finite verified range. -/
def H1 : Prop :=
  ∀ x : ℝ, 5393 ≤ x → x ≤ 10000 →
    x / (Real.log x - 1) ≤ (⌊x⌋₊.primeCounting : ℝ)

/-- The analytic tail. -/
def H2 : Prop :=
  ∀ x : ℝ, 10000 < x →
    x / (Real.log x - 1) ≤ (⌊x⌋₊.primeCounting : ℝ)

theorem main : H1 → H2 →
    OMA.R_OeisA111291_colton_conjecture_R2_H3_R1.H1 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 10000
  · exact h1 x hlo h
  · exact h2 x (by linarith)

end OMA.R_OeisA111291_colton_conjecture_R2_H3_R1_H1_R1
