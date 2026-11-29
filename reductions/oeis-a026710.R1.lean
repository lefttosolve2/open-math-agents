import OMAStatements.S_oeis_a026710
import Mathlib

/-! # Reduction oeis-a026710.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a026710_R1

open OMA.S_oeis_a026710

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 11 ≤ n → n ≤ 100 → (2 * (-(n : ℤ) + 2) * (a n : ℤ) + 2 * (-(n : ℤ) + 6) * (a (n - 1) : ℤ) + (21 * (n : ℤ) - 62) * (a (n - 2) : ℤ) + (19 * (n : ℤ) - 118) * (a (n - 3) : ℤ) + (-69 * (n : ℤ) + 296) * (a (n - 4) : ℤ) + 2 * (-25 * (n : ℤ) + 161) * (a (n - 5) : ℤ) + 3 * (25 * (n : ℤ) - 158) * (a (n - 6) : ℤ) + (25 * (n : ℤ) - 162) * (a (n - 7) : ℤ) + (-29 * (n : ℤ) + 212) * (a (n - 8) : ℤ) + 2 * (-2 * (n : ℤ) + 13) * (a (n - 9) : ℤ) + 4 * ((n : ℤ) - 8) * (a (n - 10) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 11 ≤ n → (2 * (-(n : ℤ) + 2) * (a n : ℤ) + 2 * (-(n : ℤ) + 6) * (a (n - 1) : ℤ) + (21 * (n : ℤ) - 62) * (a (n - 2) : ℤ) + (19 * (n : ℤ) - 118) * (a (n - 3) : ℤ) + (-69 * (n : ℤ) + 296) * (a (n - 4) : ℤ) + 2 * (-25 * (n : ℤ) + 161) * (a (n - 5) : ℤ) + 3 * (25 * (n : ℤ) - 158) * (a (n - 6) : ℤ) + (25 * (n : ℤ) - 162) * (a (n - 7) : ℤ) + (-29 * (n : ℤ) + 212) * (a (n - 8) : ℤ) + 2 * (-2 * (n : ℤ) + 13) * (a (n - 9) : ℤ) + 4 * ((n : ℤ) - 8) * (a (n - 10) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a026710.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a026710_R1
