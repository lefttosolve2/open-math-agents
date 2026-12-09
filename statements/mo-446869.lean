import Mathlib

theorem main {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (f : X → ℂ) (hf : Continuous f) :
    (∀ ε > 0, ∃ K : Set X, IsCompact K ∧ ∀ x ∈ Kᶜ, ‖f x‖ < ε) ↔
      ∃ g : OnePoint X → ℂ, Continuous g ∧ g OnePoint.infty = 0 ∧
        ∀ x : X, g (x : OnePoint X) = f x := by sorry