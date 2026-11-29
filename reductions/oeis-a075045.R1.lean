import OMAStatements.S_oeis_a075045
import Mathlib

/-! # Reduction oeis-a075045.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a075045_R1

open OMA.S_oeis_a075045

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100 → (8 * (2 * (n : ℤ) + 3) * (7 * (n : ℤ) + 1) * ((n : ℤ) + 1) * a n + 6 * (-252 * (n : ℤ) ^ 3 - 477 * (n : ℤ) ^ 2 - 220 * (n : ℤ) - 11) * a (n - 1) + 81 * (7 * (n : ℤ) + 8) * (3 * (n : ℤ) - 1) * (3 * (n : ℤ) + 1) * a (n - 2) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 2 ≤ n → (8 * (2 * (n : ℤ) + 3) * (7 * (n : ℤ) + 1) * ((n : ℤ) + 1) * a n + 6 * (-252 * (n : ℤ) ^ 3 - 477 * (n : ℤ) ^ 2 - 220 * (n : ℤ) - 11) * a (n - 1) + 81 * (7 * (n : ℤ) + 8) * (3 * (n : ℤ) - 1) * (3 * (n : ℤ) + 1) * a (n - 2) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075045.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a075045_R1
