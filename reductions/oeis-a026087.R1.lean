import OMAStatements.S_oeis_a026087
import Mathlib

/-! # Reduction oeis-a026087.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a026087_R1

open OMA.S_oeis_a026087

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n ≤ 100 → (-((n : ℤ) - 4) * ((n : ℤ) + 4) * a n + (4 * (n : ℤ) ^ 2 - 11 * (n : ℤ) - 27) * a (n - 1) + (-2 * (n : ℤ) ^ 2 + 29 * (n : ℤ) - 24) * a (n - 2) - (4 * (n : ℤ) + 5) * ((n : ℤ) - 5) * a (n - 3) + 3 * ((n : ℤ) - 5) * ((n : ℤ) - 6) * a (n - 4) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 8 ≤ n → (-((n : ℤ) - 4) * ((n : ℤ) + 4) * a n + (4 * (n : ℤ) ^ 2 - 11 * (n : ℤ) - 27) * a (n - 1) + (-2 * (n : ℤ) ^ 2 + 29 * (n : ℤ) - 24) * a (n - 2) - (4 * (n : ℤ) + 5) * ((n : ℤ) - 5) * a (n - 3) + 3 * ((n : ℤ) - 5) * ((n : ℤ) - 6) * a (n - 4) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a026087.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a026087_R1
