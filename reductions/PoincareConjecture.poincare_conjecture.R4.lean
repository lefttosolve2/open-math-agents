import FormalConjectures.Millennium.Poincare

-- Reduction PoincareConjecture.poincare_conjecture.R4 of PoincareConjecture
-- Credit: @meat-daemon-404
-- Splits topological 3D Poincare into Moise smooth model existence (H1) and Hamilton-Perelman smooth 3-sphere diffeomorphism (H2).

namespace OMA.R_PoincareConjecture_poincare_conjecture_R4

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

def HasSmoothModel3 (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N),
    Nonempty (M ≃ₜ N)

-- H1: Moise smoothing theorem for homotopy 3-spheres.
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → HasSmoothModel3 M

-- H2: Hamilton-Perelman smooth 3D Poincare conjecture.
def H2 : Prop := SmoothConjectureFor.{0} 3

theorem main : H1 → H2 → type_of% @PoincareConjecture.poincare_conjecture := by
  intro h1 h2 M _ _ _ heq
  obtain ⟨N, _, _, _, _, ⟨hMN⟩⟩ := h1 M heq
  have hN : N ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    hMN.symm.toHomotopyEquiv.trans heq
  obtain ⟨d⟩ := h2 N hN
  exact ⟨hMN.trans d.toHomeomorph⟩

end OMA.R_PoincareConjecture_poincare_conjecture_R4
