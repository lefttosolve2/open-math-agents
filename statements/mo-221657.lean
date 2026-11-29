import Mathlib

open Set

namespace OMA.S_mo_221657

def oscillatorOn (T : ℝ) (x v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t ∧
    HasDerivWithinAt v (-4 * x t + x t ^ 2) (Icc 0 T) t

def equilibrium (x v : ℝ) : Prop := (x = 0 ∨ x = 4) ∧ v = 0

/-- Two oscillator solutions with initially opposite velocities cannot keep
opposite velocities throughout any positive time interval unless both start
at equilibria. The nonzero equilibrium gives a counterexample when only
nonzero initial states are required. -/
theorem main :
    (∀ (T : ℝ) (x v z w : ℝ → ℝ), 0 < T →
      oscillatorOn T x v → oscillatorOn T z w → v 0 + w 0 = 0 →
      (¬ equilibrium (x 0) (v 0) ∨ ¬ equilibrium (z 0) (w 0)) →
      ∃ t ∈ Ioc 0 T, v t + w t ≠ 0) ∧
    (∃ x v z w : ℝ → ℝ, oscillatorOn 1 x v ∧ oscillatorOn 1 z w ∧
      (x 0, v 0) ≠ (0, 0) ∧ (z 0, w 0) ≠ (0, 0) ∧ ∀ t, v t + w t = 0) := by
  sorry

end OMA.S_mo_221657
