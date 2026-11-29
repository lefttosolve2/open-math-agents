import OMAStatements.S_oeis_a027028
import Mathlib

/-! # Reduction oeis-a027028.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a027028_R1

open OMA.S_oeis_a027028

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n ≤ 100 → (- ((n : ℤ) + 2) * ((n : ℤ) - 6) * (a n : ℤ) + 3 * ((n : ℤ) + 1) * (2 * (n : ℤ) - 11) * (a (n - 1) : ℤ) - (n : ℤ) * (7 * (n : ℤ) - 31) * (a (n - 2) : ℤ) - 2 * ((n : ℤ) - 3) * (4 * (n : ℤ) - 19) * (a (n - 3) : ℤ) + (5 * (n : ℤ) ^ 2 - 38 * (n : ℤ) + 84) * (a (n - 4) : ℤ) + (2 * (n : ℤ) - 5) * ((n : ℤ) - 3) * (a (n - 5) : ℤ) + 3 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * (a (n - 6) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 8 ≤ n → (- ((n : ℤ) + 2) * ((n : ℤ) - 6) * (a n : ℤ) + 3 * ((n : ℤ) + 1) * (2 * (n : ℤ) - 11) * (a (n - 1) : ℤ) - (n : ℤ) * (7 * (n : ℤ) - 31) * (a (n - 2) : ℤ) - 2 * ((n : ℤ) - 3) * (4 * (n : ℤ) - 19) * (a (n - 3) : ℤ) + (5 * (n : ℤ) ^ 2 - 38 * (n : ℤ) + 84) * (a (n - 4) : ℤ) + (2 * (n : ℤ) - 5) * ((n : ℤ) - 3) * (a (n - 5) : ℤ) + 3 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * (a (n - 6) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027028.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a027028_R1
