import Mathlib

/-!
# MathOverflow 84406: No minimizer with a zero terminal value

Source: https://mathoverflow.net/questions/84406/proving-a-variational-problem-has-no-solutions

The asker specifies the C¹ class in the comments. The minimization imposes
only the initial value; the question is whether any minimizer also vanishes at
the other endpoint. The integral is over [0, π/2], so the value of the
logarithmic expression and derivative at the single point 0 has no effect.
-/

namespace OMA.S_mo_84406

open Set

def Admissible (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 y (Icc 0 (Real.pi / 2)) ∧ y 0 = 1

noncomputable def functional (y : ℝ → ℝ) : ℝ :=
  ∫ x in 0..(Real.pi / 2),
    (Real.log (Real.sin x / (1 - Real.cos x)) + Real.pi / 2) *
      Real.sqrt (y x ^ 2 + deriv y x ^ 2) + (Real.pi / 2) * deriv y x + 1

theorem main : ∀ y : ℝ → ℝ, Admissible y →
    (∀ z : ℝ → ℝ, Admissible z → functional y ≤ functional z) →
    y (Real.pi / 2) ≠ 0 := by
  sorry

end OMA.S_mo_84406
