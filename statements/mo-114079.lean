import Mathlib

/-!
# Rational viewing points in a convex polygon

Source: https://mathoverflow.net/questions/114079

A point `p` inside or on a polygon `P` in `ℝ²` is called a *rational viewing point* if every
angle formed by `p` together with two adjacent vertices of `P` is a rational multiple of `π`.
Problem 1 of the source asks: given a convex polygon `P` that has at least one rational
viewing point in (or on) `P`, must there exist infinitely many rational viewing points in (or
on) `P`?

Conventions:
* A strictly convex `(n + 3)`-gon is represented by its vertices `v : Fin (n + 3) → ℝ²` in
  counter-clockwise cyclic order, expressed by requiring every non-endpoint vertex `v j` to lie
  strictly to the left of each directed edge `v i → v (i + 1)`.
* The region inside or on `P` is `convexHull ℝ (Set.range v)`. Vertices themselves are excluded
  from `IsRationalViewingPoint` so that every viewing angle `∠ (v i - p, v (i + 1) - p)` is
  between nonzero vectors (note that because there are only finitely many vertices, excluding
  them does not change whether the set of rational viewing points is infinite).
* Problem 2 of the source (concerning polygons formed by vanishing sums of roots of unity) is
  not separately formalized here.
-/

namespace OMA.S_mo_114079

/-- The 2D cross product (signed area) of two vectors in `ℝ²`. -/
def cross2 (u w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * w 1 - u 1 * w 0

/-- A tuple of `n + 3` points in `ℝ²` forms a strictly convex polygon in counter-clockwise
cyclic order if every non-endpoint vertex lies strictly to the left of every directed edge. -/
def IsConvexPolygon {n : ℕ} (v : Fin (n + 3) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j : Fin (n + 3), j ≠ i → j ≠ i + 1 →
    0 < cross2 (v (i + 1) - v i) (v j - v i)

/-- A point `p` in or on the polygon `P` (not equal to a vertex, so the viewing angles are
defined) is a rational viewing point if every edge subtends a rational multiple of `π` from `p`. -/
def IsRationalViewingPoint {n : ℕ} (v : Fin (n + 3) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p ∈ convexHull ℝ (Set.range v) ∧
  (∀ i : Fin (n + 3), p ≠ v i) ∧
  ∀ i : Fin (n + 3), ∃ q : ℚ,
    InnerProductGeometry.angle (v i - p) (v (i + 1) - p) = (q : ℝ) * Real.pi

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → EuclideanSpace ℝ (Fin 2)),
      IsConvexPolygon v →
      (∃ p, IsRationalViewingPoint v p) →
      Set.Infinite {p | IsRationalViewingPoint v p} := by
  sorry

end OMA.S_mo_114079
