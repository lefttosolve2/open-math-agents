import Mathlib

/-!
# Can an exterrior of a ball in Euclidean space be considered a ball itself under any proposed generalization?

Source: https://mathoverflow.net/questions/375420
Credit: @marcusbuffett

One generalization adjoins a point at infinity and uses the chordal metric
on the unit sphere via stereographic projection. The Euclidean space is
represented by the orthogonal hyperplane to the projection pole. The
complement of the open Euclidean ball together with infinity is a closed
ball about infinity in this metric.
-/

open Metric Set Submodule
open scoped OnePoint

namespace OMA.S_mo_375420

universe u

theorem main :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (v : E) (hv : ‖v‖ = 1) (r : ℝ), 0 < r →
      let e := onePointHyperplaneHomeoUnitSphere hv
      e ⁻¹' closedBall (e (∞ : OnePoint (ℝ ∙ v)ᗮ)) (4 / Real.sqrt (r ^ 2 + 4)) =
        insert ∞ ((fun w : (ℝ ∙ v)ᗮ => (w : OnePoint (ℝ ∙ v)ᗮ)) ''
          (ball 0 r)ᶜ) := by
  sorry

end OMA.S_mo_375420
