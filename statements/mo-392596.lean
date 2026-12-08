import Mathlib

/-!
# Cutting convex polygons into triangles of same diameter

Source: https://mathoverflow.net/questions/392596
Credit: @bufoproover

How can any given convex n-vertex polygon be partitioned into the least
number of triangular regions all with the same diameter? The source also
asks for a lower bound on that number depending only on n.

Here n is a natural number at least 3. The polygon is the convex hull of
its n distinct extreme vertices, with nonempty interior in the Euclidean
plane. Its vertices are indexed by Fin n, from 0 to n - 1, with no
requirement on their order. Each triangular region is the closed convex
hull of three noncollinear points.

A partition into m pieces is a family indexed by Fin m, from 0 to m - 1,
whose union is the whole polygon and whose interiors in the plane are
pairwise disjoint. Pieces may share boundary points, need not meet edge
to edge, and may use vertices other than those of the polygon. The
diameter of a region is the greatest distance between two of its points.
The common diameter is not prescribed. The minimum is taken over all
finite partitions satisfying these conditions, and the lower bound must
hold for every convex n-vertex polygon.
-/

namespace OMA.S_mo_392596

open Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsConvexPolygon (n : ℕ) (P : Set Plane) : Prop :=
  ∃ v : Fin n ↪ Plane,
    P = convexHull ℝ (Set.range v) ∧
    Set.extremePoints ℝ P = Set.range v ∧
    (interior P).Nonempty

def IsEqualDiameterPartition (P : Set Plane) {m : ℕ}
    (T : Fin m → Affine.Triangle ℝ Plane) : Prop :=
  let R : Fin m → Set Plane := fun i => (T i).closedInterior
  (⋃ i, R i) = P ∧
    Pairwise (fun i j => Disjoint (interior (R i)) (interior (R j))) ∧
    (∃ d : ℝ, ∀ i, Metric.diam (R i) = d)

theorem main :
    ∃ lowerBound : ℕ → ℕ,
      ∀ n : ℕ, 3 ≤ n → ∀ P : Set Plane, IsConvexPolygon n P →
        ∃ m : ℕ,
          IsLeast
            {k : ℕ | ∃ T : Fin k → Affine.Triangle ℝ Plane,
              IsEqualDiameterPartition P T} m ∧
          lowerBound n ≤ m := by
  sorry

end OMA.S_mo_392596
