import Mathlib

/-!
# Spanning curves by flat surfaces

Source: https://mathoverflow.net/questions/479909
Credit: @bufoproover

Given a smooth closed connected curve γ in ℝ³, is there an immersed surface S
with boundary whose Gaussian curvature is everywhere zero and whose boundary
is γ?

A smooth closed connected curve is taken to be a smooth immersion of the unit
circle, not necessarily an embedding. The boundary equality is equality as
immersed curves: a smooth identification of the circle with the entire
manifold boundary makes the restriction of the surface immersion equal to γ.
The surface is a smooth Hausdorff second-countable two-dimensional manifold
with boundary. Neither compactness nor orientability is required. Vanishing
Gaussian curvature means that the differential of a local unit normal has
rank at most one at each point, including boundary points. The normal need
only be chosen locally.
-/

namespace OMA.S_mo_479909

open Manifold
open scoped Manifold ContDiff

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev UnitCircle := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

def IsFlat {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (F : M → E3) : Prop :=
  ∀ x : M, ∃ (U : Set M) (N : M → E3),
    IsOpen U ∧ x ∈ U ∧ ContMDiffOn (𝓡∂ 2) (𝓡 3) ∞ N U ∧
    (∀ y ∈ U, ‖N y‖ = 1 ∧
      ∀ v : TangentSpace (𝓡∂ 2) y,
        inner ℝ (N y) (mfderiv (𝓡∂ 2) (𝓡 3) F y v) = 0) ∧
    Module.finrank ℝ (LinearMap.range (mfderiv (𝓡∂ 2) (𝓡 3) N x).toLinearMap) ≤ 1

theorem main :
    ∀ γ : UnitCircle → E3, IsImmersion (𝓡 1) (𝓡 3) ∞ γ →
      ∃ (M : Type) (t : TopologicalSpace M),
        letI : TopologicalSpace M := t
        ∃ (_ : T2Space M) (_ : SecondCountableTopology M)
          (c : ChartedSpace (EuclideanHalfSpace 2) M),
          letI : ChartedSpace (EuclideanHalfSpace 2) M := c
          ∃ (_ : IsManifold (𝓡∂ 2) ∞ M) (F : M → E3) (b : UnitCircle → M),
            IsImmersion (𝓡∂ 2) (𝓡 3) ∞ F ∧ IsFlat F ∧
            IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ b ∧
            Set.range b = ModelWithCorners.boundary (I := 𝓡∂ 2) (M := M) ∧
            F ∘ b = γ := by
  sorry

end OMA.S_mo_479909
