import OMAStatements.S_oeis_a026153
import Mathlib

/-! # Reduction oeis-a026153.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a026153_R1

open OMA.S_oeis_a026153

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 100 → (-((n : ℤ) + 8) * ((n : ℤ) - 118) * (a n : ℤ) + (-(n : ℤ) ^ 2 - 561 * (n : ℤ) - 2878) * (a (n - 1) : ℤ) + 2 * (38 * (n : ℤ) ^ 2 + 203 * (n : ℤ) - 1070) * (a (n - 2) : ℤ) + 2 * (-116 * (n : ℤ) ^ 2 + 781 * (n : ℤ) + 2493) * (a (n - 3) : ℤ) + (13 * (n : ℤ) ^ 2 - 1012 * (n : ℤ) + 3888) * (a (n - 4) : ℤ) + 3 * (107 * (n : ℤ) - 423) * ((n : ℤ) - 4) * (a (n - 5) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 7 ≤ n → (-((n : ℤ) + 8) * ((n : ℤ) - 118) * (a n : ℤ) + (-(n : ℤ) ^ 2 - 561 * (n : ℤ) - 2878) * (a (n - 1) : ℤ) + 2 * (38 * (n : ℤ) ^ 2 + 203 * (n : ℤ) - 1070) * (a (n - 2) : ℤ) + 2 * (-116 * (n : ℤ) ^ 2 + 781 * (n : ℤ) + 2493) * (a (n - 3) : ℤ) + (13 * (n : ℤ) ^ 2 - 1012 * (n : ℤ) + 3888) * (a (n - 4) : ℤ) + 3 * (107 * (n : ℤ) - 423) * ((n : ℤ) - 4) * (a (n - 5) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a026153.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a026153_R1
