import Mathlib

/-!
# Foliation of surface all of whose leaves are circles

Source: https://mathoverflow.net/questions/155201
Credit: @SirMacke

Let `S` be a compact orientable surface with boundary, and `𝓕` a foliation of `S` all of whose
leaves are closed circles, the boundary components being leaves. Then either there is a
homeomorphism `S ≃ [0,1] × S¹` taking `𝓕` to the foliation by the circles `{x} × S¹`, or a
homeomorphism `S ≃ S¹ × S¹` taking `𝓕` to the foliation by the circles `{x} × S¹`.

Conventions (Mathlib has neither foliations nor orientability of manifolds, so both are defined
below; the source does not fix a regularity, we take the standard smooth reading):
* `S` is a compact, connected (a "surface" is connected; otherwise a disjoint union of two annuli
  is a counterexample), Hausdorff smooth 2-manifold with (possibly empty) boundary, modelled on
  the half-plane `EuclideanHalfSpace 2 = {x : ℝ² | 0 ≤ x 0}` (`𝓡∂ 2`).
* Orientable: there is an atlas of smooth charts whose transition maps have positive Jacobian
  determinant everywhere on their overlaps (boundary points included).
* A foliation by circles is given by its leaf relation `r : Setoid S`. Foliated charts: every
  point lies in the domain of a smooth chart `e` whose image is a box
  `{p | p 0 ∈ (a,b), p 1 ∈ (c,d)}` (intersected with the half-plane), in which each plaque
  `{p 0 = const}` lies in a single leaf. Since plaques are parallel to the boundary line
  `{p 0 = 0}`, the boundary components are unions of leaves, as the source assumes.
* "All leaves are closed circles": every leaf, with the subspace topology, is homeomorphic to the
  circle. (Then every leaf is exactly one plaque-chain class, i.e. a genuine leaf.)
* "Takes `𝓕` to the product foliation": `x, y` lie in the same leaf iff the first coordinates of
  `ψ x` and `ψ y` agree.
-/

namespace OMA.S_mo_155201

open Manifold Set
open scoped ContDiff

/-- An oriented atlas: smooth charts covering `M` whose transition maps have positive Jacobian
determinant at every point of the overlaps. -/
def Orientable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] : Prop :=
  ∃ A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M,
    (∀ x : M, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det
        ((fderivWithin ℝ ((e'.extend (𝓡∂ 2)) ∘ (e.extend (𝓡∂ 2)).symm)
          (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

/-- `r` is the leaf relation of a smooth foliation of `M` by curves parallel to the boundary:
every point is in a smooth chart with box-shaped image, each of whose plaques `{p 0 = const}`
lies in a single leaf. -/
def IsFoliation (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (r : Setoid M) : Prop :=
  ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M, x ∈ e.source ∧
    (∃ a b c d : ℝ, e.target = {p | p.1 0 ∈ Ioo a b ∧ p.1 1 ∈ Ioo c d}) ∧
    ∀ y ∈ e.source, ∀ z ∈ e.source, (e y).1 0 = (e z).1 0 → r y z

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M],
      Orientable M → ∀ r : Setoid M, IsFoliation M r →
      (∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) →
      (∃ ψ : M ≃ₜ (Icc (0 : ℝ) 1 × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) ∨
      (∃ ψ : M ≃ₜ (Circle × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) := by
  sorry

end OMA.S_mo_155201
