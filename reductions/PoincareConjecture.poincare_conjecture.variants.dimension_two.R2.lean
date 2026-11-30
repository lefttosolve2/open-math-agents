import FormalConjectures.Millennium.Poincare
import Mathlib

/-!
# Smooth Reduction of the 2D Poincaré Conjecture via Radó's Theorem

Reduces `PoincareConjecture.poincare_conjecture.variants.dimension_two`
(every Hausdorff topological 2-manifold homotopy equivalent to `S^2` is homeomorphic
to `S^2`) to:
- `H1` (Radó's Smoothing Theorem): every Hausdorff topological 2-manifold homotopy
  equivalent to `S^2` is homeomorphic to a smooth 2-manifold `N`.
- `H2` (Smooth 2D Poincaré Conjecture / Uniformization): every smooth Hausdorff
  2-manifold homotopy equivalent to `S^2` is diffeomorphic to `S^2`.

In `main`, composing the homeomorphism `M ≃ₜ N` with `M ≃ₕ S^2` yields `N ≃ₕ S^2`,
and the diffeomorphism `N ≃ₘ⟮𝓡 2, 𝓡 2⟯ S^2` induces a homeomorphism `N ≃ₜ S^2`,
hence `M ≃ₜ S^2`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2

open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

/-- Radó's smoothing theorem: every Hausdorff topological 2-manifold homotopy equivalent
to `S^2` is homeomorphic to a smooth Hausdorff 2-manifold. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) N),
      IsManifold (𝓡 2) ∞ N ∧ Nonempty (M ≃ₜ N)

/-- Smooth 2D Poincaré conjecture: every smooth Hausdorff 2-manifold homotopy equivalent
to `S^2` is diffeomorphic to `S^2`. -/
def H2 : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N],
    N ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Nonempty (N ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem main :
    H1 → H2 → type_of% @PoincareConjecture.poincare_conjecture.variants.dimension_two := by
  intro h1 h2 M _ _ _ hhom
  obtain ⟨N, _, _, _, hman, ⟨hMN⟩⟩ := h1 M hhom
  have hNhom : N ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hMN.symm.toHomotopyEquiv.trans hhom
  obtain ⟨hNS⟩ := h2 N hNhom
  exact ⟨hMN.trans hNS.toHomeomorph⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2
