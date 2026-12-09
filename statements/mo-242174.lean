import Mathlib

theorem main (α : ∀ m n p : ℕ, (Fin (m + n + p) → ℤ) → (Fin (m + n + p) → ℤ))
    (hα : ∀ m n p (v : Fin (m + n + p) → ℤ) (i : Fin (m + n + p)),
      α m n p v i = if (i : ℕ) < m ∨ m + n ≤ (i : ℕ) then -v i else v i) :
    (∀ m n p, Function.Involutive (α m n p)) ∧ ∃ m p, α m 0 p ≠ id := by sorry