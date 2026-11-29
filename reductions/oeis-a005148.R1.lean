import OMAStatements.S_oeis_a005148
import Mathlib

/-! # Reduction oeis-a005148.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a005148_R1

open OMA.S_oeis_a005148

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → (∃ u : ℤ, Odd u ∧ a n = 2 ^ (3 * (weight n - 1)) * u)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 0 < n → (∃ u : ℤ, Odd u ∧ a n = 2 ^ (3 * (weight n - 1)) * u)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005148.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a005148_R1
