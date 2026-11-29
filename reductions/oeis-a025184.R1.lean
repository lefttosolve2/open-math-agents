import OMAStatements.S_oeis_a025184
import Mathlib

/-! # Reduction oeis-a025184.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a025184_R1

open OMA.S_oeis_a025184

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 100 → (33 * (n : ℤ) * (3 * (n : ℤ) - 1) * (3 * (n : ℤ) - 2) * a n + 11 * (2047 * (n : ℤ) ^ 3 - 10725 * (n : ℤ) ^ 2 + 17192 * (n : ℤ) - 8520) * a (n - 1) + 9 * (-4397 * (n : ℤ) ^ 3 - 10169 * (n : ℤ) ^ 2 + 110500 * (n : ℤ) - 145368) * a (n - 2) - 54 * (2 * (n : ℤ) - 5) * (5353 * (n : ℤ) ^ 2 - 33313 * (n : ℤ) + 53904) * a (n - 3) - 115668 * (2 * (n : ℤ) - 5) * (2 * (n : ℤ) - 7) * ((n : ℤ) - 4) * a (n - 4) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 4 ≤ n → (33 * (n : ℤ) * (3 * (n : ℤ) - 1) * (3 * (n : ℤ) - 2) * a n + 11 * (2047 * (n : ℤ) ^ 3 - 10725 * (n : ℤ) ^ 2 + 17192 * (n : ℤ) - 8520) * a (n - 1) + 9 * (-4397 * (n : ℤ) ^ 3 - 10169 * (n : ℤ) ^ 2 + 110500 * (n : ℤ) - 145368) * a (n - 2) - 54 * (2 * (n : ℤ) - 5) * (5353 * (n : ℤ) ^ 2 - 33313 * (n : ℤ) + 53904) * a (n - 3) - 115668 * (2 * (n : ℤ) - 5) * (2 * (n : ℤ) - 7) * ((n : ℤ) - 4) * a (n - 4) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025184.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a025184_R1
