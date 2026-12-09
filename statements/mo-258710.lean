import Mathlib

theorem main {X : Type*} (φ : ℕ → X → Prop) (h : ∀ n : ℕ, ∃ x : X, φ n x) :
    ∃ f : ℕ → X, ∀ n : ℕ, φ n (f n) := by sorry