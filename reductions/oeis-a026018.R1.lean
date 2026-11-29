import OMAStatements.S_oeis_a026018
import Mathlib

/-! # Reduction oeis-a026018.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a026018_R1

open OMA.S_oeis_a026018

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 100 → (-((n : ℤ) + 5) * (3 * (n : ℤ) - 37) * a n + 3 * (-(n : ℤ) ^ 2 - 84 * (n : ℤ) - 173) * a (n - 1) + 2 * (32 * (n : ℤ) ^ 2 + 295 * (n : ℤ) + 254) * a (n - 2) - 8 * ((n : ℤ) + 25) * (2 * (n : ℤ) - 5) * a (n - 3) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 6 ≤ n → (-((n : ℤ) + 5) * (3 * (n : ℤ) - 37) * a n + 3 * (-(n : ℤ) ^ 2 - 84 * (n : ℤ) - 173) * a (n - 1) + 2 * (32 * (n : ℤ) ^ 2 + 295 * (n : ℤ) + 254) * a (n - 2) - 8 * ((n : ℤ) + 25) * (2 * (n : ℤ) - 5) * a (n - 3) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a026018.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a026018_R1
