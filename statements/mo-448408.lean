import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Spacing of the negative local minima of the continued fraction of repeated integrals

Source: https://mathoverflow.net/questions/448408
Credit: @sturdy4days

The edited question asks whether the differences of consecutive argmins for
the constant input function 1 tend to 4/e. It lists them in decreasing order
along the negative real axis. We use ordinary strict local minima of the finite
real values of the continued fraction. This excludes its poles, as raised in
the comments on the original question.
-/

namespace OMA.S_mo_448408

open Filter
open scoped Topology

/-- Numerator and denominator of the convergent stopping after the coefficient
s^n/n!. At n = 0 the empty tail gives 1; at n = 1 the fraction is 1/(1+s). -/
noncomputable def continuants (s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | 1 => (1, 1 + s)
  | n + 2 => continuants s (n + 1) +
      (s ^ (n + 2) / ((n + 2).factorial : ℝ)) • continuants s n

/-- At a regular point the finite fractions have eventually nonzero denominators
and converge to the finite real value y. -/
def HasValue (s y : ℝ) : Prop :=
  (∀ᶠ n in atTop, (continuants s n).2 ≠ 0) ∧
    Tendsto (fun n => (continuants s n).1 / (continuants s n).2) atTop (𝓝 y)

/-- A strict local minimum at a point of the real domain of the fraction. -/
def IsMinimum (s : ℝ) : Prop :=
  ∃ y, HasValue s y ∧ ∃ r > (0 : ℝ), ∀ t : ℝ, t ≠ s → |t - s| < r →
    ∃ z, HasValue t z ∧ y < z

/-- Enumerate all negative strict local minima in decreasing order. Their
successive spacings tend to the period conjectured in the source. -/
theorem main :
    ∃ xs : ℕ → ℝ, StrictAnti xs ∧
      (∀ x : ℝ, x ∈ Set.range xs ↔ x < 0 ∧ IsMinimum x) ∧
      Tendsto (fun n => xs n - xs (n + 1)) atTop (𝓝 (4 / Real.exp 1)) := by
  sorry

end OMA.S_mo_448408
