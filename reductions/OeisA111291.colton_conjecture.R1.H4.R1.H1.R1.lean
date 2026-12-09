import OMAReductions.R_OeisA111291_colton_conjecture_R1_H4_R1
import Mathlib

/-!
# Step `OeisA111291…H4.R1.H1.R1`: split the domain into a finite range and a tail

`H1` of that reduction is a lower bound for the prime-counting function:

    ∀ x : ℝ, 5393 ≤ x → x / (log x - 1) ≤ (⌊x⌋₊.primeCounting : ℝ)

This is the shape of bound that is proved in two halves, so the split is the classical one:

* `H1` — the **finite range** `5393 ≤ x ≤ 10000`. Here every quantity can be checked concretely: the bound only
  needs to hold at finitely many integers, and each can be verified by a direct computation of `π`.
* `H2` — the **tail** `10000 < x`. Here no finite check is possible, and the bound must come from an analytic
  lower estimate for `π` (elementary estimates such as those of Rosser–Schoenfeld, whose verification thresholds are
  exactly of this kind).

The two halves are nonempty, disjoint and exhaustive. This is not an arbitrary threshold: splitting a numerical
bound into "verified by computation up to `X`" plus "analytic estimate beyond `X`" is the standard structure of
every such result, and `10000` is large enough for the analytic estimate to be available while leaving the finite
part tractable. `main` supplies the case by `by_cases` on `x ≤ 10000`.
-/

-- Reduction OeisA111291.colton_conjecture.R1.H4.R1.H1.R1 of step
-- OeisA111291.colton_conjecture.R1.H4.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA111291_colton_conjecture_R1_H4_R1_H1_R1

/-- The finite verified range. -/
def H1 : Prop :=
  ∀ x : ℝ, 5393 ≤ x → x ≤ 10000 →
    x / (Real.log x - 1) ≤ (⌊x⌋₊.primeCounting : ℝ)

/-- The analytic tail. -/
def H2 : Prop :=
  ∀ x : ℝ, 10000 < x →
    x / (Real.log x - 1) ≤ (⌊x⌋₊.primeCounting : ℝ)

theorem main : H1 → H2 →
    OMA.R_OeisA111291_colton_conjecture_R1_H4_R1.H1 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 10000
  · exact h1 x hlo h
  · exact h2 x (by linarith)

end OMA.R_OeisA111291_colton_conjecture_R1_H4_R1_H1_R1
