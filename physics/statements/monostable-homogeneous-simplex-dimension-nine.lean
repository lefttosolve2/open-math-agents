import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid

/-!
# Is There a Monostable Homogeneous Simplex in Dimension Nine?

Formal statement for `physics/statements/monostable-homogeneous-simplex-dimension-nine.lean`.
Problem: https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine
-/

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

/-- Euclidean `9`-space `ℝ⁹`. -/
abbrev Euclidean9 : Type := EuclideanSpace ℝ (Fin 9)

/-- Facet `F_k` of a nondegenerate `9`-simplex `Δ ⊂ ℝ⁹` opposite vertex `k ∈ Fin 10` is *stable*
if the orthogonal projection of the centroid `G` of `Δ` onto the affine hull of `F_k` lies in the
relative interior (`intrinsicInterior ℝ`) of the convex hull of `F_k`'s vertices. -/
def IsStableSimplexFacet9 (Δ : Affine.Simplex ℝ Euclidean9 9) (k : Fin 10) : Prop :=
  let facet := Δ.faceOpposite k
  ((facet.orthogonalProjectionSpan Δ.centroid : Euclidean9)) ∈
    intrinsicInterior ℝ (convexHull ℝ (Set.range facet.points))

/-- A nondegenerate homogeneous `9`-simplex in `ℝ⁹` is *monostable* if exactly one of its `10`
facets is stable. -/
def IsMonostableSimplex9 (Δ : Affine.Simplex ℝ Euclidean9 9) : Prop :=
  ∃! k : Fin 10, IsStableSimplexFacet9 Δ k

/-- Existence of a monostable homogeneous nondegenerate `9`-simplex in `ℝ⁹`. -/
theorem main :
    ∃ (Δ : Affine.Simplex ℝ Euclidean9 9), IsMonostableSimplex9 Δ := by
  sorry

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
