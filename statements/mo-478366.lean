import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Distance from a point to a closed geodesic

Source https://mathoverflow.net/questions/478366
Question by Skywalker. Argument and formalization by @siddsg7.

We prove the bound for geodesic metric spaces with curvature bounded
below by c > 0 in the sense of spherical triangle comparison. This
includes the complete connected Riemannian manifolds in the question.
The standard bridges from Riemannian geometry are external. Hopf–Rinow
gives minimizing segments, and Toponogov gives the comparison property
below from sectional curvature at least c. A nonconstant closed
geodesic, parametrized by arc length, is periodic and locally distance
preserving. We require neither a diameter estimate nor smoothness
of the distance function.

The comparison sphere of radius 1/√c is represented by unit vectors in
three-space, so inner products are cosines of distances multiplied by
√c. The perimeter restriction puts all six distances in the angular
range [0,π] by the triangle inequality. For m on the side
xy, the distance pm is at least the corresponding spherical distance.
This gives the inequality in the final line of the triangle condition
because cosine decreases on [0,π].
-/

namespace OMA.S_mo_478366

open Set Metric Real
open scoped RealInnerProductSpace

abbrev Model := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [MetricSpace M]

structure Comparison (M : Type) [MetricSpace M] (c : ℝ) : Prop where
  segment : ∀ x y : M, ∀ r : ℝ, 0 ≤ r → r ≤ dist x y →
    ∃ z : M, dist x z = r ∧ dist x z + dist z y = dist x y
  triangle : ∀ p x y m : M,
    √c * (dist p x + dist p y + dist x y) < 2 * π →
    dist x m + dist m y = dist x y →
    ∃ P X Y W : Model, ‖P‖ = 1 ∧ ‖X‖ = 1 ∧ ‖Y‖ = 1 ∧ ‖W‖ = 1 ∧
      ⟪P,X⟫ = cos (√c * dist p x) ∧ ⟪P,Y⟫ = cos (√c * dist p y) ∧
      ⟪X,Y⟫ = cos (√c * dist x y) ∧
      ⟪X,W⟫ = cos (√c * dist x m) ∧ ⟪Y,W⟫ = cos (√c * dist m y) ∧
      cos (√c * dist p m) ≤ ⟪P,W⟫

def ClosedGeodesic (γ : ℝ → M) : Prop :=
  Continuous γ ∧ (∃ T > 0, Function.Periodic γ T) ∧
    ∀ t : ℝ, ∃ r > 0, ∀ a ∈ Icc (t-r) (t+r), ∀ b ∈ Icc (t-r) (t+r),
      dist (γ a) (γ b) = |a-b|

def Claim : Prop :=
  ∀ (M : Type) [MetricSpace M] (c : ℝ), 0 < c → Comparison M c →
    ∀ γ : ℝ → M, ClosedGeodesic γ →
      ∀ p : M, infDist p (range γ) ≤ π / (2 * √c)

theorem main : Claim := by
  sorry

end OMA.S_mo_478366
