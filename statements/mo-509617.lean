import Mathlib

/-!
# Triangulation of spacelike convex Polytopes into spacelike simplices

Source: https://mathoverflow.net/questions/509617
Credit: @bufoproover

In ℝⁿ, for a positive integer n, the slope of a vector is the absolute
value of its first coordinate divided by the Euclidean norm of its
orthogonal projection onto the complement of the first coordinate axis.
The first coordinate is indexed by 0 in `Fin n`. The zero vector has
slope zero, and a nonzero vector with zero projection has infinite slope.

Let P be a full-dimensional convex polytope, represented as the convex
hull of a finite set of points and required to have nonempty interior.
Suppose that wherever its boundary has a tangent hyperplane, the
supremum of slopes of vectors in that hyperplane is strictly less than 1.
Equivalently, for each facet, the norm of the projection of its unit
normal onto the complement of the first coordinate axis is strictly
less than the absolute value of its first coordinate. A facet is a
nonempty intersection with a supporting hyperplane whose affine span
has dimension n − 1. It suffices to test outward unit normals, since
the inequality is unchanged by reversing the normal.

Must P admit a triangulation into n-simplices with the same strict
facet slope condition? The triangulation is a finite geometric
simplicial complex whose maximal simplices all have n + 1 affinely
independent vertices and whose closed convex hulls cover P. Distinct
simplices meet only in a common face or not at all, so the union need
not be disjoint on the boundary of each simplex. Additional vertices
are allowed. The source notes the case n = 2 and singles out n = 3
and n = 4 as cases of particular interest.
-/

namespace OMA.S_mo_509617

def HasSpacelikeFacets {n : ℕ} (i : Fin n)
    (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ‖a‖ = 1 →
    (∀ x ∈ P, inner ℝ a x ≤ b) →
    let F : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ P | inner ℝ a x = b}
    F.Nonempty →
    Module.finrank ℝ (affineSpan ℝ F).direction + 1 = n →
    ‖a - a i • EuclideanSpace.single i (1 : ℝ)‖ < |a i|

theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (V : Finset (EuclideanSpace ℝ (Fin n))),
      let P := convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))
      (interior P).Nonempty →
      HasSpacelikeFacets ⟨0, hn⟩ P →
      ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
        K.faces.Finite ∧
        P = (⋃ s ∈ K.facets, convexHull ℝ (↑s : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∀ s ∈ K.facets, s.card = n + 1 ∧
          HasSpacelikeFacets ⟨0, hn⟩
            (convexHull ℝ (↑s : Set (EuclideanSpace ℝ (Fin n)))) := by
  sorry

end OMA.S_mo_509617
