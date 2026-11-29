import OMAStatements.S_oeis_a026573
import Mathlib

/-! # Reduction oeis-a026573.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a026573_R1

open OMA.S_oeis_a026573

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n ≤ 100 → (-2 * ((n : ℤ) - 4) * ((n : ℤ) + 4) * (a n : ℤ) + (5 * (n : ℤ) ^ 2 - 5 * (n : ℤ) - 46) * (a (n - 1) : ℤ) + (4 * (n : ℤ) ^ 2 + (n : ℤ) + 18) * (a (n - 2) : ℤ) + (-11 * (n : ℤ) ^ 2 + 24 * (n : ℤ) - 16) * (a (n - 3) : ℤ) + 2 * ((n : ℤ) - 2) * (2 * (n : ℤ) - 5) * (a (n - 4) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 8 ≤ n → (-2 * ((n : ℤ) - 4) * ((n : ℤ) + 4) * (a n : ℤ) + (5 * (n : ℤ) ^ 2 - 5 * (n : ℤ) - 46) * (a (n - 1) : ℤ) + (4 * (n : ℤ) ^ 2 + (n : ℤ) + 18) * (a (n - 2) : ℤ) + (-11 * (n : ℤ) ^ 2 + 24 * (n : ℤ) - 16) * (a (n - 3) : ℤ) + 2 * ((n : ℤ) - 2) * (2 * (n : ℤ) - 5) * (a (n - 4) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a026573.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a026573_R1
