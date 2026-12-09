import Mathlib

theorem main {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    (¬ ∃ P : Set (Set X), (∀ U ∈ P, IsOpen U) ∧ (∀ U ∈ P, U.Nonempty) ∧ P.Pairwise Disjoint ∧
        (∀ g : G, ∀ U ∈ P, (fun x => g • x) '' U ∈ P) ∧ Dense (⋃₀ P) ∧ P.Nontrivial ∧
        (∃ U ∈ P, ∀ x, U ≠ {x})) ↔
    ((∀ U : Set X, IsOpen U → (∀ g : G, (fun x => g • x) '' U = U) → U = ∅ ∨ Dense U) ∧
     (∀ U : Set X, IsOpen U → U.Nonempty → ∃ g : G, (fun x => g • x) '' U ≠ U ∧
        ¬ Disjoint U ((fun x => g • x) '' U))) := by sorry