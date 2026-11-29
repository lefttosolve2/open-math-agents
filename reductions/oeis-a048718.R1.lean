import OMAStatements.S_oeis_a048718
import Mathlib

/-! # Reduction oeis-a048718.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a048718_R1

open OMA.S_oeis_a048718

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → ((a n ^^^ 14 * a n = 15 * a n) ∧ ((3 * a n) ^^^ (9 * a n) = 10 * a n) ∧ ((3 * a n) ^^^ (13 * a n) = 14 * a n) ∧ ((5 * a n) ^^^ (9 * a n) = 12 * a n) ∧ ((5 * a n) ^^^ (11 * a n) = 14 * a n) ∧ ((6 * a n) ^^^ (11 * a n) = 13 * a n) ∧ ((7 * a n) ^^^ (9 * a n) = 14 * a n) ∧ ((7 * a n) ^^^ (10 * a n) = 13 * a n) ∧ ((7 * a n) ^^^ (11 * a n) = 12 * a n) ∧ ((12 * a n) ^^^ (21 * a n) = 25 * a n) ∧ ((12 * a n) ^^^ (37 * a n) = 41 * a n))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ((a n ^^^ 14 * a n = 15 * a n) ∧ ((3 * a n) ^^^ (9 * a n) = 10 * a n) ∧ ((3 * a n) ^^^ (13 * a n) = 14 * a n) ∧ ((5 * a n) ^^^ (9 * a n) = 12 * a n) ∧ ((5 * a n) ^^^ (11 * a n) = 14 * a n) ∧ ((6 * a n) ^^^ (11 * a n) = 13 * a n) ∧ ((7 * a n) ^^^ (9 * a n) = 14 * a n) ∧ ((7 * a n) ^^^ (10 * a n) = 13 * a n) ∧ ((7 * a n) ^^^ (11 * a n) = 12 * a n) ∧ ((12 * a n) ^^^ (21 * a n) = 25 * a n) ∧ ((12 * a n) ^^^ (37 * a n) = 41 * a n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048718.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a048718_R1
