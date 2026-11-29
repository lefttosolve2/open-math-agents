import Mathlib

/-!
# OEIS A357196

`a(n)` (`n >= 0`): Number of regions in a hexagon when `n` internal hexagons are drawn between
the `6 * n` points that divide each side into `n + 1` equal parts.

Conjecture (OEIS A357196):
'Conjecture: a(n) = 6*n^2 + 1 for hexagons that only contain simple intersections when cut by
n internal hexagons.'

Following OEIS A357196, A357197, and A357198, the planar dissection of a regular hexagon by `n`
internal hexagons has:
- `6 * (n + 1)` boundary vertices (the `6` outer vertices plus the `6 * n` division points) and
  some number of interior intersection points where two or more internal segments cross, giving
  `numVertices n = A357197(n)`;
- `6 * (n + 1)` boundary edges plus, for each of the `6 * n` internal segments, `k + 1` sub-edges
  where `k` is the number of interior intersection points lying on that segment, giving
  `numEdges n = A357198(n)`;
- `numRegions n = numEdges n - numVertices n + 1` regions by Euler's formula.
-/

namespace OMA.S_oeis_a357196

/-- The `i`-th vertex of the regular hexagon inscribed in the unit circle in `ℝ × ℝ`. -/
noncomputable def hexVertex (i : ℕ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * (i : ℝ) / 6), Real.sin (2 * Real.pi * (i : ℝ) / 6))

/-- Linear interpolation `(1 - t) * p + t * q` in `ℝ × ℝ`. -/
def lerp2 (t : ℝ) (p q : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

/-- The `j`-th division point (`1 <= j <= n`) on side `i` of the regular hexagon when each side
is divided into `n + 1` equal parts. -/
noncomputable def divPoint (n j i : ℕ) : ℝ × ℝ :=
  lerp2 ((j : ℝ) / ((n + 1 : ℕ) : ℝ)) (hexVertex i) (hexVertex (i + 1))

/-- A point `p` lies strictly in the interior of the `i`-th side of the `j`-th internal hexagon. -/
def OnInternalSeg (n j i : ℕ) (p : ℝ × ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ u < 1 ∧ p = lerp2 u (divPoint n j i) (divPoint n j (i + 1))

/-- Index of an internal segment: `(j, i)` stands for side `i.1` of the `(j.1 + 1)`-th internal
hexagon. -/
abbrev SegId (n : ℕ) := Fin n × Fin 6

/-- The set of all interior intersection points where at least two distinct internal segments
cross. -/
def interiorIntersections (n : ℕ) : Set (ℝ × ℝ) :=
  { p | ∃ s1 s2 : SegId n, s1 ≠ s2 ∧
      OnInternalSeg n (s1.1.1 + 1) s1.2.1 p ∧ OnInternalSeg n (s2.1.1 + 1) s2.2.1 p }

/-- The set of interior intersection points lying on a given internal segment `s`. -/
def segInteriorPts (n : ℕ) (s : SegId n) : Set (ℝ × ℝ) :=
  { p | p ∈ interiorIntersections n ∧ OnInternalSeg n (s.1.1 + 1) s.2.1 p }

/-- Total number of vertices `A357197(n)` of the dissected hexagon. -/
noncomputable def numVertices (n : ℕ) : ℕ :=
  6 * (n + 1) + (interiorIntersections n).ncard

/-- Total number of edges `A357198(n)` of the dissected hexagon. -/
noncomputable def numEdges (n : ℕ) : ℕ :=
  6 * (n + 1) + ∑ s : SegId n, ((segInteriorPts n s).ncard + 1)

/-- Number of regions `A357196(n)` in the dissected hexagon, by Euler's formula. -/
noncomputable def numRegions (n : ℕ) : ℕ :=
  numEdges n - numVertices n + 1

/-- The dissection by `n` internal hexagons contains only simple intersections: no three pairwise
distinct internal segments meet at a common interior point. -/
def OnlySimpleIntersections (n : ℕ) : Prop :=
  ∀ p : ℝ × ℝ, ∀ s1 s2 s3 : SegId n,
    s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 →
    OnInternalSeg n (s1.1.1 + 1) s1.2.1 p →
    OnInternalSeg n (s2.1.1 + 1) s2.2.1 p →
    OnInternalSeg n (s3.1.1 + 1) s3.2.1 p → False

/-- OEIS A357196 conjecture: Whenever a regular hexagon cut by `n` internal hexagons contains
only simple intersections, the number of regions is `6 * n^2 + 1`. -/
theorem main :
    ∀ n : ℕ, OnlySimpleIntersections n → numRegions n = 6 * n ^ 2 + 1 := by
  sorry

end OMA.S_oeis_a357196
