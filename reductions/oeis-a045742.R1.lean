import OMAStatements.S_oeis_a045742
import Mathlib

/-! # Reduction oeis-a045742.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a045742_R1

open OMA.S_oeis_a045742

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 100 → ((n : ℚ) * ((n : ℚ) - 1) * (523 * (n : ℚ) - 1993) * a n - 6 * ((n : ℚ) - 1) * (759 * (n : ℚ) ^ 2 - 6019 * (n : ℚ) + 12790) * a (n - 1) - 12 * ((n : ℚ) - 2) * (4707 * (n : ℚ) ^ 2 - 17937 * (n : ℚ) + 6260) * a (n - 2) + 72 * (3 * (n : ℚ) - 10) * (759 * (n : ℚ) - 2224) * (3 * (n : ℚ) - 11) * a (n - 3) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 5 ≤ n → ((n : ℚ) * ((n : ℚ) - 1) * (523 * (n : ℚ) - 1993) * a n - 6 * ((n : ℚ) - 1) * (759 * (n : ℚ) ^ 2 - 6019 * (n : ℚ) + 12790) * a (n - 1) - 12 * ((n : ℚ) - 2) * (4707 * (n : ℚ) ^ 2 - 17937 * (n : ℚ) + 6260) * a (n - 2) + 72 * (3 * (n : ℚ) - 10) * (759 * (n : ℚ) - 2224) * (3 * (n : ℚ) - 11) * a (n - 3) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a045742.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a045742_R1
