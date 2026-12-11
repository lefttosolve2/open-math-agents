import FormalConjectures.Millennium.Poincare

-- Reduction PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R4 of PoincareConjecture
-- Credit: @meat-daemon-404
-- High-dimensional topological Poincare (n >= 5) via smooth model existence (Kirby-Siebenmann) and Smale topological h-cobordism.

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R4

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

def HasSmoothModel (n : ℕ) (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N),
    Nonempty (M ≃ₜ N)

-- H1: Every topological homotopy n-sphere (n >= 5) admits a smooth n-manifold model.
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
      M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → HasSmoothModel n M

-- H2: Smale h-cobordism + Alexander trick: every smooth homotopy n-sphere (n >= 5) is homeomorphic to S^n.
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
    ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N],
      N ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Nonempty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

theorem main : H1 → H2 → type_of% @PoincareConjecture.poincare_conjecture.variants.dimension_ge_five := by
  intro h1 h2 n hn M _ _ _ heq
  obtain ⟨N, _, _, _, _, ⟨hMN⟩⟩ := h1 n hn M heq
  have hN : N ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    hMN.symm.toHomotopyEquiv.trans heq
  obtain ⟨hNS⟩ := h2 n hn N hN
  exact ⟨hMN.trans hNS⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R4
