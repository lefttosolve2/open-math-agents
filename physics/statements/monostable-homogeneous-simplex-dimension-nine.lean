import Mathlib

/-!
Formal statement of the physics problem monostable-homogeneous-simplex-dimension-nine:
Is there a monostable homogeneous simplex in dimension nine?
https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim: there **is** a monostable homogeneous (uniform-density) simplex in `ℝ⁹`.

Conventions (from the problem's statement): `Δ ⊂ ℝ^d` is a nondegenerate `d`-simplex of uniform density with
centroid `G` (the mean of its vertices). A facet `F` of `Δ` is *stable* if the orthogonal projection of `G`
onto the affine hull of `F` lies in the relative interior of `F`; `Δ` is *monostable* if exactly one of its
`d+1` facets is stable.
-/

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

open scoped BigOperators

/-- A point of `ℝ^9`. -/
abbrev Pt := Fin 9 → ℝ

/-- The standard inner product on `ℝ^9`. -/
noncomputable def ip (x y : Pt) : ℝ := ∑ t, x t * y t

/-- The ten vertices of a `9`-simplex. -/
abbrev Vertices := Fin 10 → Pt

/-- The centroid: the mean of the ten vertices. -/
noncomputable def centroid (v : Vertices) : Pt := fun t => (1 / 10) * ∑ i, v i t

/-- The simplex is nondegenerate: the nine edge vectors from vertex `0` are linearly independent. -/
def Nondegenerate (v : Vertices) : Prop :=
  LinearIndependent ℝ (fun j : Fin 9 => v ⟨j.val + 1, by omega⟩ - v 0)

/-- The affine hull of facet `i` (the span of the vertices other than `i`) contains `p`, with `p` in the
relative interior: there are strictly positive barycentric coordinates summing to one. -/
def InRelInteriorFacet (v : Vertices) (i : Fin 10) (p : Pt) : Prop :=
  ∃ w : Fin 10 → ℝ,
    (∀ j, j ≠ i → 0 < w j) ∧
    (∑ j ∈ (Finset.univ.erase i), w j = 1) ∧
    p = ∑ j ∈ (Finset.univ.erase i), w j • v j

/-- Facet `i` is stable: the orthogonal projection of the centroid onto the affine hull of facet `i` lies in
its relative interior. -/
noncomputable def Stable (v : Vertices) (i : Fin 10) : Prop :=
  ∃ p : Pt,
    InRelInteriorFacet v i p ∧
    ∀ j k : Fin 10, j ≠ i → k ≠ i → ip (centroid v - p) (v j - v k) = 0

/-- The simplex is monostable: exactly one facet is stable. -/
noncomputable def Monostable (v : Vertices) : Prop :=
  ∃! i : Fin 10, Stable v i

/-- **The problem.** There is a monostable homogeneous simplex in `ℝ⁹`. -/
theorem main : ∃ v : Vertices, Nondegenerate v ∧ Monostable v := by
  sorry

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
