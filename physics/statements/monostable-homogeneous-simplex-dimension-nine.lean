import Mathlib

/-!
# Physics problem `monostable-homogeneous-simplex-dimension-nine`

Is there a monostable homogeneous simplex in dimension nine?

https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine

## The objects

A `9`-simplex has `10` vertices; they are encoded here as `v : Fin 10 -> EuclideanSpace ℝ (Fin 9)`
and it is nondegenerate when they are affinely independent.

The simplex has uniform density, so its centre of mass `G` is the mean of its vertices
(`centroid`).  The facet `i` is the convex hull of the vertices `v j` with `j != i`.

* A facet `i` is **stable** when the orthogonal projection of `G` onto the affine hull of the
  facet lies in the relative interior of the facet.  Spelled out, that is: a point `p` of the
  affine hull of the facet, i.e. `p = sum j != i, lam j * v j` with `sum j != i, lam j = 1`, all
  of whose barycentric coordinates `lam j` are strictly positive, and which is the orthogonal
  projection, i.e. `G - p` is orthogonal to every direction `v j - p` of the facet.
* The simplex is **monostable** when exactly one of its ten facets is stable
  (`∃! i, Stable v i`).

## The statement

The problem asks whether a monostable homogeneous simplex exists in `ℝ^9`; it is known that none
exists for `d <= 8` and that one exists in dimension `10`.  `main` states the existence in
dimension nine; a disproof is its negation, the assertion that no `9`-simplex has exactly one
stable facet.
-/

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

/-- The space `ℝ^9` carrying the simplex. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 9)

/-- The centre of mass of a simplex of uniform density: the mean of its vertices. -/
def centroid (v : Fin 10 → V) : V := (1 / 10 : ℝ) • ∑ i, v i

/-- The vertices span a nondegenerate simplex: they are affinely independent. -/
def Nondegenerate (v : Fin 10 → V) : Prop :=
  AffineIndependent ℝ v

/-- The point of the affine hull of the facet opposite `i` with barycentric coordinates `lam`. -/
def facetPoint (v : Fin 10 → V) (i : Fin 10) (lam : Fin 10 → ℝ) : V :=
  ∑ j ∈ Finset.univ.erase i, lam j • v j

/-- The facet opposite `i` is stable: the orthogonal projection of the centre of mass onto the
affine hull of the facet lies in its relative interior.  Equivalently, it has strictly positive
barycentric coordinates `lam j` (`j != i`) summing to one and the residual `G - p` is orthogonal
to the facet. -/
def Stable (v : Fin 10 → V) (i : Fin 10) : Prop :=
  ∃ lam : Fin 10 → ℝ,
    (∀ j, j ≠ i → 0 < lam j) ∧
      (∑ j ∈ Finset.univ.erase i, lam j) = 1 ∧
      (∀ j, j ≠ i → ⟪centroid v - facetPoint v i lam, v j - facetPoint v i lam⟫_ℝ = 0)

/-- Exactly one facet of the simplex is stable. -/
def Monostable (v : Fin 10 → V) : Prop :=
  ∃! i : Fin 10, Stable v i

/-- There is a monostable homogeneous simplex in dimension nine. -/
theorem main : ∃ v : Fin 10 → V, Nondegenerate v ∧ Monostable v := by
  sorry

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
