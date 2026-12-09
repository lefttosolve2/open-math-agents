import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1
import Mathlib

/-!
# Step `RiemannHypothesis.li_criterion_rhs.R1.H1.R1.H2.R1`: split the critical strip at `σ = 3/4`

`H2` of that reduction is the zero-free assertion for the upper half of the critical strip:

    ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0

The split is at `σ = 3/4`, and it is the classical division of the strip rather than an arbitrary cut:

* `H1` — `s.re ≤ 3/4`: the **middle** of the strip. Here the Euler product gives no direct help, and the usual
  tools are the functional equation and the argument principle.
* `H2` — `3/4 < s.re`: the region **near the line `σ = 1`**. This is where the Euler product converges
  absolutely and the standard non-vanishing argument (via `log ζ` and the `3 + 4cos θ + cos 2θ ≥ 0` inequality)
  applies; it is the region in which zero-freeness is classically easiest.

The two halves are nonempty, disjoint and exhaustive within `1/2 < σ < 1`, and they genuinely require different
arguments — a proof valid near `σ = 1` says nothing about the middle. `main` supplies the case by `by_cases`.
-/

-- Reduction RiemannHypothesis.li_criterion_rhs.R1.H1.R1.H2.R1 of step
-- RiemannHypothesis.li_criterion_rhs.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R1

/-- The middle of the strip, `σ ≤ 3/4`. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → s.re ≤ 3 / 4 → riemannZeta s ≠ 0

/-- The region near `σ = 1`, `3/4 < σ`. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → 3 / 4 < s.re → riemannZeta s ≠ 0

theorem main : H1 → H2 →
    OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1.H2 := by
  intro h1 h2 s hhalf hone him
  by_cases h : s.re ≤ 3 / 4
  · exact h1 s hhalf hone him h
  · exact h2 s hhalf hone him (by linarith)

end OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R1
