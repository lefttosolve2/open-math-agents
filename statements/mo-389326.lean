import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UnitInterval

/-!
# Nearby convex sets in nearby CAT(0) spaces

Source: Anton Petrunin, https://mathoverflow.net/questions/389326
Credit: @Groundfrontdev
-/

namespace OMA.S_mo_389326

/-- A constant-speed geodesic parameterized on the unit interval. -/
def IsGeodesic {X : Type*} [MetricSpace X] (γ : unitInterval → X) : Prop :=
  ∀ s t : unitInterval, dist (γ s) (γ t) = |(s : ℝ) - t| * dist (γ 0) (γ 1)

/-- Every pair is joined by a geodesic and every geodesic satisfies the CAT(0)
squared-distance comparison. See Bačák, *Old and new challenges in Hadamard spaces*, (1). -/
def CATZero (X : Type*) [MetricSpace X] : Prop :=
  (∀ p q : X, ∃ γ : unitInterval → X, γ 0 = p ∧ γ 1 = q ∧ IsGeodesic γ) ∧
  ∀ γ : unitInterval → X, IsGeodesic γ → ∀ (z : X) (t : unitInterval),
    dist z (γ t) ^ 2 ≤ (1 - (t : ℝ)) * dist z (γ 0) ^ 2 + (t : ℝ) * dist z (γ 1) ^ 2 -
      (t : ℝ) * (1 - (t : ℝ)) * dist (γ 0) (γ 1) ^ 2

/-- In a CAT(0) space the metric interval between two points is their unique segment. -/
def GeodesicallyConvex {X : Type*} [MetricSpace X] (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ z : X, dist x z + dist z y = dist x y → z ∈ K

/-- For fixed `X` and `K`, can every desired Hausdorff tolerance be attained by requiring
sufficiently small additive distortion? Both estimates use the same homeomorphism. -/
theorem main :
    ∀ (X : Type) [MetricSpace X], CATZero X → ∀ K : Set X, GeodesicallyConvex K →
    ∀ b : ℝ, 0 < b → ∃ a : ℝ, 0 < a ∧
    ∀ (Y : Type) [MetricSpace Y], CATZero Y → ∀ ι : X ≃ₜ Y,
      (∀ x y : X, |dist (ι x) (ι y) - dist x y| ≤ a) →
      ∃ C : Set Y, GeodesicallyConvex C ∧ Metric.hausdorffEDist (ι '' K) C ≤ ENNReal.ofReal b := by
  sorry

end OMA.S_mo_389326
