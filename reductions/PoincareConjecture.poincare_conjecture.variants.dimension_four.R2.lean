import FormalConjectures.Millennium.Poincare

-- Reduction PoincareConjecture.poincare_conjecture.variants.dimension_four.R2 of PoincareConjecture
-- Credit: @meat-daemon-404
-- Freedman 4D topological Poincare via compactness (H1), punctured R^4 engulfing (H2), and one-point compactification uniqueness (H3).

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R2

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

def HasEuclideanPuncturedModel4 (M : Type) [TopologicalSpace M] : Prop :=
  ∃ x : M, Nonempty ({y : M // y ≠ x} ≃ₜ EuclideanSpace ℝ (Fin 4))

-- H1: Every Hausdorff topological 4-manifold homotopy equivalent to S^4 is compact.
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → CompactSpace M

-- H2: Freedman engulfing / Casson handle theorem: a compact homotopy 4-sphere minus a point is homeomorphic to R^4.
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → HasEuclideanPuncturedModel4 M

-- H3: Uniqueness of the one-point compactification of R^4.
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    HasEuclideanPuncturedModel4 M →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

theorem main : H1 → H2 → H3 →
    type_of% @PoincareConjecture.poincare_conjecture.variants.dimension_four := by
  intro h1 h2 h3 M _ _ _ heq
  have : CompactSpace M := h1 M heq
  exact h3 M (h2 M heq)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R2
