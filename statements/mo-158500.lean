import Mathlib

/-!
# Making a convex polyhedron with two sheets of paper

Source: https://mathoverflow.net/questions/158500

The cross-post at https://math.stackexchange.com/questions/673617 asks which face
counts are realizable as the two sheets vary. The nine-face case asks for the
existence of a pair of sheets and a folding. We model a folded sheet by an
embedding assembled from rigid placements of finitely many planar triangles.
-/

namespace OMA.S_mo_158500

open Set MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The closed convex hull of four distinct extreme points in the plane. -/
def IsConvexQuadrilateral (sheet : Set Plane) : Prop :=
  ∃ corners : Fin 4 → Plane,
    Function.Injective corners ∧
    sheet = convexHull ℝ (range corners) ∧
    sheet.extremePoints ℝ = range corners

/-- A folding preserves Euclidean distances on each triangle of a finite subdivision. -/
def IsFoldedSheet (sheet : Set Plane) (place : Plane → Space) : Prop :=
  ContinuousOn place sheet ∧ InjOn place sheet ∧
    ∃ (n : ℕ) (vertices : Fin n → Fin 3 → Plane),
      let triangle := fun i => convexHull ℝ (range (vertices i))
      (⋃ i, triangle i) = sheet ∧
      (∀ i, (interior (triangle i)).Nonempty) ∧
      Pairwise (fun i j => Disjoint (interior (triangle i)) (interior (triangle j))) ∧
      ∀ i, ∀ x ∈ triangle i, ∀ y ∈ triangle i, dist (place x) (place y) = dist x y

/-- Facets are the two-dimensional intersections with supporting planes. -/
def facets (solid : Set Space) : Set (Set Space) :=
  {face | Module.finrank ℝ (affineSpan ℝ face).direction = 2 ∧
    ∃ (normal : Space) (height : ℝ),
      normal ≠ 0 ∧ (∀ x ∈ solid, inner ℝ normal x ≤ height) ∧
      face = {x ∈ solid | inner ℝ normal x = height}}

/-- Two equal-perimeter convex quadrilaterals can be folded and glued along their
entire boundaries to give a convex polyhedron with exactly nine facets. -/
theorem main :
    ∃ (s t : Set Plane) (vertices : Finset Space) (foldS foldT : Plane → Space),
      let solid := convexHull ℝ (vertices : Set Space)
      IsConvexQuadrilateral s ∧ IsConvexQuadrilateral t ∧
      Measure.hausdorffMeasure 1 (frontier s) = Measure.hausdorffMeasure 1 (frontier t) ∧
      IsFoldedSheet s foldS ∧ IsFoldedSheet t foldT ∧
      foldS '' frontier s = foldT '' frontier t ∧
      foldS '' s ∩ foldT '' t = foldS '' frontier s ∧
      foldS '' s ∪ foldT '' t = frontier solid ∧
      (interior solid).Nonempty ∧ (facets solid).ncard = 9 := by
  sorry

end OMA.S_mo_158500
