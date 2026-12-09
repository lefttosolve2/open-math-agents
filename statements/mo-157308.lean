import Mathlib

theorem main : Irrational Real.pi ↔ ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N,
    ⌊Real.pi * (10:ℝ)^(n+1)⌋ % 10 = ⌊Real.pi * (10:ℝ)^(n+p+1)⌋ % 10 := by
  sorry