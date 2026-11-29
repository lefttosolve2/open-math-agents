import OMAStatements.S_oeis_a047881
import Mathlib

/-! # Reduction oeis-a047881.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a047881_R1

open OMA.S_oeis_a047881

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 11 < n → n ≤ 100 → ((a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 5) + a (n - 8) + a (n - 9) - a (n - 10))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 11 < n → ((a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 5) + a (n - 8) + a (n - 9) - a (n - 10))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047881.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a047881_R1
