import Mathlib

/-!
# Classical Poincaré conjecture via 4D topology

Source: https://arxiv.org/abs/2103.16001
Credit: @SirMacke

Classical Poincaré conjecture (smooth category): every homotopy 3-sphere, i.e. a closed
(compact, Hausdorff, second countable) smooth 3-manifold homotopy equivalent to the 3-sphere,
is diffeomorphic to the 3-sphere.  Smooth means `C^∞` (`⊤`).
-/

namespace OMA.S_arxiv_2103_16001

open scoped Manifold ContDiff

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M],
      Nonempty (ContinuousMap.HomotopyEquiv M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
      Nonempty (Diffeomorph (𝓡 3) (𝓡 3) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) := by
  sorry

end OMA.S_arxiv_2103_16001
