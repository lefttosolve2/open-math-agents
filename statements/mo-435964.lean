import Mathlib

/-!
# The time integral of the four-dimensional heat kernel with real drift parameter

MathOverflow question 435964 and the answer by Carlo Beenakker.
https://mathoverflow.net/questions/435964/heat-conduction-type-equation-in-4d/435986

Here x is the distinguished fourth coordinate and r is the transverse radius.
Away from the spatial origin, integrating the given kernel over positive time
produces the stated Green function. For any nonzero real parameter, this
integral grows without bound in the direction of the exponential factor.
-/

namespace OMA.S_mo_435964

open Filter MeasureTheory Set

noncomputable def heatKernel (ξ t x r : ℝ) : ℝ :=
  Real.exp (ξ * x) * Real.exp (-(x ^ 2 + r ^ 2) / (4 * t)) / (4 * t ^ 2)

noncomputable def timeIntegral (ξ x r : ℝ) : ℝ :=
  ∫ t in Ioi 0, heatKernel ξ t x r

theorem main :
    (∀ ξ x r : ℝ, 0 < x ^ 2 + r ^ 2 →
      timeIntegral ξ x r = Real.exp (ξ * x) / (x ^ 2 + r ^ 2)) ∧
    (∀ ξ r : ℝ, 0 < ξ → Tendsto (fun x ↦ timeIntegral ξ x r) atTop atTop) ∧
    (∀ ξ r : ℝ, ξ < 0 → Tendsto (fun x ↦ timeIntegral ξ x r) atBot atTop) := by
  sorry

end OMA.S_mo_435964
