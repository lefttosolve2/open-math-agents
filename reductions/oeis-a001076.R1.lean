import OMAStatements.S_oeis_a001076
import Mathlib

/-! # Reduction oeis-a001076.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a001076_R1

open OMA.S_oeis_a001076

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → ((2 : ℤ) * (A001076 (n + 1) : ℤ) = (A001076 (n + 2) : ℤ) - (A001077 (n + 1) : ℤ))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ((2 : ℤ) * (A001076 (n + 1) : ℤ) = (A001076 (n + 2) : ℤ) - (A001077 (n + 1) : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001076.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a001076_R1
