import Mathlib

/-! Source: https://mathoverflow.net/questions/262185 -/

namespace OMA.S_mo_262185

/-- For a surjective homomorphism of real Lie groups onto a connected
target, countably many source components suffice for surjectivity on
the identity component. The hypotheses only use the underlying
topological groups and their finite-dimensional real charts. -/
theorem main : ∀ (m n : ℕ) (B C : Type*) [Group B] [Group C]
    [TopologicalSpace B] [TopologicalSpace C] [IsTopologicalGroup B]
    [IsTopologicalGroup C] [T2Space B] [T2Space C]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [ConnectedSpace C]
    [Countable (ConnectedComponents B)]
    (f : B →* C) (hc : Continuous f) (hs : Function.Surjective f),
    f '' connectedComponent (1 : B) = Set.univ := by sorry

end OMA.S_mo_262185
