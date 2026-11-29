import OMAStatements.S_oeis_a027179
import Mathlib

/-! # Reduction oeis-a027179.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a027179_R1

open OMA.S_oeis_a027179

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 100 → (-((n : ℤ) + 2) * (3 * (n : ℤ) - 20) * a n - ((n : ℤ) + 1) * (3 * (n : ℤ) - 11) * a (n - 1) + (33 * (n : ℤ) ^ 2 - 180 * (n : ℤ) - 100) * a (n - 2) + (15 * (n : ℤ) ^ 2 - 56 * (n : ℤ) + 1) * a (n - 3) + 2 * (-51 * (n : ℤ) ^ 2 + 313 * (n : ℤ) - 208) * a (n - 4) - 12 * ((n : ℤ) - 1) * ((n : ℤ) - 4) * a (n - 5) + 8 * (9 * (n : ℤ) - 11) * ((n : ℤ) - 5) * a (n - 6) + 4 * (-24 * (n : ℤ) ^ 2 + 196 * (n : ℤ) - 365) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 6 ≤ n → (-((n : ℤ) + 2) * (3 * (n : ℤ) - 20) * a n - ((n : ℤ) + 1) * (3 * (n : ℤ) - 11) * a (n - 1) + (33 * (n : ℤ) ^ 2 - 180 * (n : ℤ) - 100) * a (n - 2) + (15 * (n : ℤ) ^ 2 - 56 * (n : ℤ) + 1) * a (n - 3) + 2 * (-51 * (n : ℤ) ^ 2 + 313 * (n : ℤ) - 208) * a (n - 4) - 12 * ((n : ℤ) - 1) * ((n : ℤ) - 4) * a (n - 5) + 8 * (9 * (n : ℤ) - 11) * ((n : ℤ) - 5) * a (n - 6) + 4 * (-24 * (n : ℤ) ^ 2 + 196 * (n : ℤ) - 365) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027179.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a027179_R1
