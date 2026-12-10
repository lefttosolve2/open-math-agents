import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regularity of a function for which every point is a Lebesgue point

Source: https://mathoverflow.net/questions/188257
Credit: @Midvoy

For a locally integrable real function on Euclidean space, assume the average
absolute deviation from its value tends to zero at every point. Then the
function is a pointwise limit of smooth functions (hence of Baire class one)
and is approximately continuous at every point.
-/

namespace OMA.S_mo_188257

open Filter MeasureTheory Metric
open scoped ContDiff Topology

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A Lebesgue point for the given pointwise representative of the function. -/
def LebesguePoint {d : ℕ} (f : E d → ℝ) (x : E d) : Prop :=
  Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r, ‖f y - f x‖) (𝓝[>] 0) (𝓝 0)

/-- Each set on which the deviation is at least `ε > 0` has density zero at `x`. -/
def ApproximatelyContinuousAt {d : ℕ} (f : E d → ℝ) (x : E d) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ ↦
    volume.real ({y | ε ≤ ‖f y - f x‖} ∩ closedBall x r) / volume.real (closedBall x r))
    (𝓝[>] 0) (𝓝 0)

theorem main : ∀ (d : ℕ) (f : E d → ℝ), LocallyIntegrable f volume →
    (∀ x, LebesguePoint f x) →
    (∃ u : ℕ → E d → ℝ, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) ∧
    ∀ x, ApproximatelyContinuousAt f x := by
  sorry

end OMA.S_mo_188257
