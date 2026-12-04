import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The average exposed area of an optimally shaped draining cup

Source: https://mathoverflow.net/questions/447083
Credit: @sturdy4days

The cup is a surface of revolution. We use nonnegative absolutely continuous
radius profiles on a finite height interval. This gives an almost-everywhere
wall slope and permits the pointed ends of the profile in the question.
The objective is equation (2), including the bottom disk and the shrinking
liquid surface. The final comparison is the conjecture explicitly labeled in
the question.
-/

namespace OMA.S_mo_447083

/-- The radius is specified only between the bottom and the rim. -/
def admissible (h : ℝ) (r : ℝ → ℝ) : Prop :=
  0 < h ∧ AbsolutelyContinuousOnInterval r 0 h ∧ ∀ z ∈ Set.Icc 0 h, 0 ≤ r z

noncomputable def volume (h : ℝ) (r : ℝ → ℝ) : ℝ :=
  Real.pi * ∫ z in (0 : ℝ)..h, (r z)^2

noncomputable def averageArea (h : ℝ) (r : ℝ → ℝ) : ℝ :=
  Real.pi * (r 0)^2 +
  Real.pi^2 / volume h r * (∫ s in (0 : ℝ)..h, (r s)^4) +
  2 * Real.pi^2 / volume h r * (∫ s in (0 : ℝ)..h,
    r s * (∫ z in s..h, (r z)^2) * Real.sqrt (1 + (deriv r s)^2))

/-- A global minimizer at fixed initial liquid volume, with height free. -/
def optimalAtVolume (V h : ℝ) (r : ℝ → ℝ) : Prop :=
  admissible h r ∧ volume h r = V ∧
    ∀ (k : ℝ) (s : ℝ → ℝ), admissible k s → volume k s = V →
      averageArea h r ≤ averageArea k s

theorem main :
    ∀ V : ℝ, 0 < V →
      (∃ (h : ℝ) (r : ℝ → ℝ), optimalAtVolume V h r) ∧
      ∀ (h : ℝ) (r : ℝ → ℝ), optimalAtVolume V h r →
        averageArea h r = 4 * Real.pi * (sSup (r '' Set.Icc 0 h))^2 := by
  sorry

end OMA.S_mo_447083
