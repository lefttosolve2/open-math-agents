import Mathlib

theorem main {G M N : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace N]
    [MulAction G M] [MulAction G N] [ContinuousConstSMul G M] [ContinuousConstSMul G N]
    (hfree : ∀ (g : G) (p : M), g • p = p → g = 1)
    (U1 : Set M) (V1 : Set N) (hU1 : IsOpen U1) (hV1 : IsOpen V1)
    (s1 : M → N) (hs1 : Set.MapsTo s1 U1 V1) :
    ∃ (U : Set M) (V : Set N) (s : M → N),
      IsOpen U ∧ IsOpen V ∧ (∀ g : G, ∀ p ∈ U, g • p ∈ U) ∧ (∀ g : G, ∀ q ∈ V, g • q ∈ V) ∧
      U1 ⊆ U ∧ V1 ⊆ V ∧ Set.MapsTo s U V ∧ (∀ g : G, ∀ p ∈ U, s (g • p) = g • s p) ∧
      ∃ A ⊆ U1, (∀ p ∈ U, ∃ g : G, g • p ∈ A) ∧ ∀ p ∈ A, s p = s1 p := by sorry