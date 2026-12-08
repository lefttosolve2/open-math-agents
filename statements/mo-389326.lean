import Mathlib

/-!
# Nearby convex set in a nearby space

Source: https://mathoverflow.net/questions/389326
Credit: @bufoproover

Let K be a convex subset of a CAT(0) metric space X. If another CAT(0)
metric space X' is sufficiently close to X, must X' contain a convex
subset K' close to K?

The spaces are a-close if there is a homeomorphism ι from X to X' such
that the absolute change in distance is at most a for every pair of
points of X. Relative to that same homeomorphism, K and K' are b-close
if the extended Hausdorff distance in X' between ι(K) and K' is at most b.

A geodesic segment from x to y is a path on the closed unit interval
with endpoints x and y whose distances are those of the parameter
interval scaled by the distance from x to y. Convexity means containing
every such segment between points of the subset. The CAT(0) condition
requires geodesic segments between all pairs of points and the squared
Euclidean comparison inequality for every vertex and every point on
the opposite segment. Completeness is not required, and the subsets
need not be closed, bounded, or nonempty.

The question is whether for each fixed X and K and every real b > 0
there is a real a > 0 that works for every CAT(0) target X' and every
homeomorphism with additive distortion at most a, with K' allowed to
depend on the target and the homeomorphism. The source suspects a
negative answer, so the theorem states the negation of this assertion.

The source notes that the answer is affirmative for all of Euclidean
three-space, but leaves open the cases of a ball in that space and of
Lobachevsky space. The question arose from the compactness problem for
convex hulls in CAT(0) spaces.
-/

namespace OMA.S_mo_389326

def IsGeodesic {X : Type*} [MetricSpace X] {x y : X} (γ : Path x y) : Prop :=
  ∀ s t : unitInterval, dist (γ s) (γ t) = dist (s : ℝ) (t : ℝ) * dist x y

def IsCATZero (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ γ : Path x y, IsGeodesic γ) ∧
  (∀ (x y z : X) (γ : Path x y), IsGeodesic γ →
    ∀ t : unitInterval,
      dist z (γ t) ^ 2 ≤
        (1 - (t : ℝ)) * dist z x ^ 2 + (t : ℝ) * dist z y ^ 2 -
          (t : ℝ) * (1 - (t : ℝ)) * dist x y ^ 2)

def GeodesicallyConvex {X : Type*} [MetricSpace X] (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ γ : Path x y, IsGeodesic γ →
    ∀ t : unitInterval, γ t ∈ K

theorem main :
    ¬ (∀ (X : Type*) [MetricSpace X], IsCATZero X →
      ∀ K : Set X, GeodesicallyConvex K →
        ∀ b : ℝ, 0 < b →
          ∃ a : ℝ, 0 < a ∧
            ∀ (X' : Type*) [MetricSpace X'], IsCATZero X' →
              ∀ ι : X ≃ₜ X',
                (∀ x y : X, |dist (ι x) (ι y) - dist x y| ≤ a) →
                ∃ K' : Set X', GeodesicallyConvex K' ∧
                  Metric.hausdorffEDist (ι '' K) K' ≤ ENNReal.ofReal b) := by
  sorry

end OMA.S_mo_389326
