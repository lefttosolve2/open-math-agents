import OMAStatements.S_oeis_a026732
import Mathlib

/-! # Reduction oeis-a026732.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a026732_R1

open OMA.S_oeis_a026732

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n ≤ 100 → ((-(n : ℤ) + 1) * (a n : ℤ) + 2 * (a (n - 1) : ℤ) + 3 * (3 * (n : ℤ) - 7) * (a (n - 2) : ℤ) - 10 * (a (n - 3) : ℤ) + (-23 * (n : ℤ) + 95) * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) + (11 * (n : ℤ) - 95) * (a (n - 6) : ℤ) + 2 * (a (n - 7) : ℤ) + 4 * ((n : ℤ) - 7) * (a (n - 8) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 8 ≤ n → ((-(n : ℤ) + 1) * (a n : ℤ) + 2 * (a (n - 1) : ℤ) + 3 * (3 * (n : ℤ) - 7) * (a (n - 2) : ℤ) - 10 * (a (n - 3) : ℤ) + (-23 * (n : ℤ) + 95) * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) + (11 * (n : ℤ) - 95) * (a (n - 6) : ℤ) + 2 * (a (n - 7) : ℤ) + 4 * ((n : ℤ) - 7) * (a (n - 8) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a026732.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a026732_R1
