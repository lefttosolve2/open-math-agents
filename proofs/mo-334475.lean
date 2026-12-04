import OMAStatements.S_mo_334475
import Mathlib

-- A proper nontrivial divisor d gives x = d with gcd d n = d; conversely gcd x n
-- is itself a divisor of n.

theorem OMA.solution : type_of% @OMA.S_mo_334475.main := by
  intro n
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    refine ⟨d, ?_, ?_⟩
    · rw [Nat.gcd_eq_left h3]; exact h1
    · rw [Nat.gcd_eq_left h3]; exact h2
  · rintro ⟨x, h1, h2⟩
    exact ⟨Nat.gcd x n, h1, h2, Nat.gcd_dvd_right x n⟩
