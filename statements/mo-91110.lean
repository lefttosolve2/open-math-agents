import Mathlib

theorem main : ∃ (K : Type) (_ : TopologicalSpace K), CompactSpace K ∧ T2Space K ∧ ¬ TopologicalSpace.MetrizableSpace K ∧ ∃ A : Subalgebra ℂ C(K, ℂ), IsClosed (A : Set C(K, ℂ)) ∧ (∀ x y : K, x ≠ y → ∃ f ∈ A, f x ≠ f y) ∧ A ≠ ⊤ := by sorry