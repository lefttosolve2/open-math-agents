import OMAReductions.R_PoincareConjecture_poincare_conjecture_R2_H2_R1
import Mathlib

/-!
# Automatic Second-Countability & Urysohn Metrizability of Compact Hausdorff 3-Manifolds (`PoincareConjecture.R2.H2.R1.H2.R1`)

We deepen `OMA.R_PoincareConjecture_poincare_conjecture_R2_H2_R1.H2` (the compact simply connected
topological Poincaré conjecture) by discharging the point-set metrizability hypotheses:

1. **Compact 3-Manifold Second-Countability & Urysohn Metrizability (`H1`)**: every compact
   Hausdorff topological 3-manifold `M` (`[CompactSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]`)
   is automatically second-countable (via a finite open cover by Euclidean coordinate charts) and
   metrizable (via Urysohn's metrization theorem for compact Hausdorff second-countable spaces).
2. **Metrizable Simply Connected 3-Manifold Poincaré Core (`H2`)**: equips the topological
   Poincaré conjecture with `[SecondCountableTopology M]` and `[MetrizableSpace M]`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R2_H2_R1_H2_R1

open TopologicalSpace

/-- Every compact Hausdorff topological 3-manifold is automatically second-countable and metrizable. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
    SecondCountableTopology M ∧ MetrizableSpace M

/-- Topological Poincaré conjecture restricted to second-countable metrizable compact simply
connected 3-manifolds. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [SecondCountableTopology M] [MetrizableSpace M],
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_R2_H2_R1.H2 := by
  intro hmet h2 M _ _ _ _ _
  have ⟨h2nd, hm⟩ := hmet M
  exact @h2 M _ _ _ _ _ h2nd hm

end OMA.R_PoincareConjecture_poincare_conjecture_R2_H2_R1_H2_R1
