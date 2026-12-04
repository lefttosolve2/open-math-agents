import Mathlib

/-!
# Banach charts on continuous mapping spaces

[MathOverflow question 381011](https://mathoverflow.net/questions/381011)
asks about continuous maps from a compact topological manifold to another
topological manifold. We use nonempty Hausdorff second-countable manifolds
without boundary. We read Banach manifold in the topological sense discussed
in the thread, with charts into a real Banach space and continuous chart
transitions. The mapping space carries the compact-open topology.
-/

namespace OMA.S_mo_381011

universe u v

theorem main : ∀ (m n : ℕ) (M : Type u) (N : Type v)
    [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [Nonempty M] [Nonempty N] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    ∃ (E : Type (max u v)) (hE : NormedAddCommGroup E),
      letI : NormedAddCommGroup E := hE
      ∃ _ : NormedSpace ℝ E, CompleteSpace E ∧ Nonempty (ChartedSpace E C(M, N)) := by
  sorry

end OMA.S_mo_381011
