import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Can a spherical gradient exponential collapse a set of positive volume?

Source: https://mathoverflow.net/questions/481633, by Andreea M.
Credit: @lzhzju

We keep the ambient dimension as a parameter. On the unit sphere its
Riemannian volume and the ambient (d−1)-dimensional Hausdorff measure have the
same null sets. A smooth function on the sphere admits a smooth ambient
extension by radial extension in an annulus and a smooth cutoff. Hence we
can give the intrinsic gradient and Hessian using ambient derivatives.
-/

namespace OMA.S_mo_481633

open MeasureTheory
open scoped ContDiff

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def tangentGradient {d : ℕ} (F : Ambient d → ℝ) (x : Ambient d) : Ambient d :=
  gradient F x - inner ℝ (gradient F x) x • x

/-- The unit-sphere exponential of the tangent gradient. The displayed
formula also gives x when its tangent argument vanishes. -/
noncomputable def transport {d : ℕ} (F : Ambient d → ℝ) (x : Ambient d) : Ambient d :=
  let v := tangentGradient F x
  Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v

/-- Along a spherical geodesic with initial velocity v, the ambient
acceleration at time zero is −‖v‖² x. -/
def positiveHessian {d : ℕ} (F : Ambient d → ℝ) : Prop :=
  ∀ x : Ambient d, ‖x‖ = 1 → ∀ v : Ambient d, inner ℝ x v = 0 → v ≠ 0 →
    0 < (1 - inner ℝ (gradient F x) x) * ‖v‖ ^ 2 +
      iteratedFDeriv ℝ 2 F x ![v, v]

theorem main : ∀ d : ℕ,
    (∃ (F : Ambient d → ℝ) (S : Set (Ambient d)), ContDiff ℝ ∞ F ∧ positiveHessian F ∧
      S ⊆ {x | ‖x‖ = 1} ∧
      0 < Measure.hausdorffMeasure (↑(d - 1) : ℝ) S ∧
      Measure.hausdorffMeasure (↑(d - 1) : ℝ) (transport F '' S) = 0) ↔ 3 ≤ d := by
  sorry

end OMA.S_mo_481633
