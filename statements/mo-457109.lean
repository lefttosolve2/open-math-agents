import Mathlib

theorem main (D : ℕ → ℕ) (h : ∀ a b : ℕ, D (a * b) = a * D b + D a * b) :
    D 0 = 0 ∧ D 1 = 0 := by sorry