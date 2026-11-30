import Mathlib

/-!
# Rigidity of isoradial graphs

Mircea asks whether a plane graph with finite polygonal faces of one circumradius
can contain a prescribed 1-separated set among its vertices.
Source: https://mathoverflow.net/questions/128653/rigidity-of-isoradial-graphs
Formalization: @mikaeldusenne

The graph is represented by its closed faces. A simple polygon with concyclic
vertices is their convex hull, and each of those vertices is an extreme point.
Thus the edges and vertices of the face-to-face tiling give the embedded graph.
The common circumradius is chosen after the prescribed set.

The universal formulation also covers the convention that a separated net must
be relatively dense. Every 1-separated set extends to a maximal 1-separated
set, which meets every open unit ball. An embedding containing the larger set
also contains the original one.
-/

namespace OMA.S_mo_128653

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The closed polygon spanned by a face's vertices. -/
def polygon (vertices : Finset Plane) : Set Plane :=
  convexHull ℝ (vertices : Set Plane)

/-- A locally finite tiling of the plane by cyclic polygons of circumradius `δ`.
The intersection of two distinct polygons is a face of each, allowing the empty
face, a common vertex, or an entire common edge. -/
structure IsoradialTiling (δ : ℝ) (faces : Set (Finset Plane)) : Prop where
  cyclic : ∀ f ∈ faces, ∃ center : Plane, ∀ v ∈ f, dist v center = δ
  nondegenerate : ∀ f ∈ faces, (interior (polygon f)).Nonempty
  covers : ∀ p : Plane, ∃ f ∈ faces, p ∈ polygon f
  locallyFinite : LocallyFinite (fun f : faces => polygon f.val)
  faceToFace : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ g →
    IsExtreme ℝ (polygon f) (polygon f ∩ polygon g)

theorem main :
    ∀ Γ : Set Plane, Γ.Pairwise (fun x y => 1 ≤ dist x y) →
      ∃ δ : ℝ, 0 < δ ∧ ∃ faces : Set (Finset Plane),
        IsoradialTiling δ faces ∧ ∀ p ∈ Γ, ∃ f ∈ faces, p ∈ f := by
  sorry

end OMA.S_mo_128653
