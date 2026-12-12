import Mathlib

/-!
Formal statement of the physics problem monostable-homogeneous-simplex-dimension-nine: Is there a monostable homogeneous simplex in R^9?
https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* A `d`-simplex in `R^d` is given by an injective vertex map `v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`
  (injectivity is the "nondegenerate" condition; affine independence of `d + 1` points in `R^d`
  is equivalent to injectivity only in dimension `d`, where `d + 1` points are affinely
  independent iff no one of them lies in the affine hull of the others).
* The centroid is `G = (1/(d+1)) • ∑ i, v i` (the mean of the vertices).
* A facet `F_i` (opposite `v i`) is the affine hull of the other vertices; the orthogonal
  projection of `G` onto `affineSpan ℝ {v j | j ≠ i}` is the nearest point of that affine hull to
  `G`, and it must lie in the relative interior of the facet, i.e. it is a strict convex
  combination of the facet's vertices with all coefficients positive.
* Monostable: exactly one facet is stable.
-/

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

open scoped BigOperators
open Finset

/-- The affine hull of a finite set of vertices, as a set of points. -/
def affineHullOf {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  affineSpan ℝ (v '' ({j : Fin (d + 1) | j ≠ i} : Set (Fin (d + 1))))

/-- A facet is stable when the orthogonal projection of the centroid onto its affine hull is
in the relative interior of the facet: a strict convex combination of its vertices. -/
def IsStableFacet {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) : Prop :=
  ∃ w : Fin (d + 1) → ℝ,
    (∀ j, j ≠ i → 0 < w j) ∧ (∀ j, j = i → w j = 0) ∧ (∑ j, w j = 1) ∧
    (∑ j, w j • v j) = (1 / (d + 1 : ℝ)) • ∑ j, v j

/-- The simplex is monostable when exactly one facet is stable. -/
def Monostable {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Function.Injective v ∧ ∃! i : Fin (d + 1), IsStableFacet v i

/-- The question: is there a monostable homogeneous simplex in `R^9`? -/
theorem main : (∃ v : Fin 10 → EuclideanSpace ℝ (Fin 9), Monostable v) ∨
    ¬ ∃ v : Fin 10 → EuclideanSpace ℝ (Fin 9), Monostable v := by
  sorry

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
