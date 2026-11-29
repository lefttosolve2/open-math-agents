import OMAStatements.S_oeis_a047098
import Mathlib

/-! # Reduction oeis-a047098.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a047098_R1

open OMA.S_oeis_a047098

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 100 → (2 * (n : ℤ) * (2 * (n : ℤ) - 1) * a n + (-71 * (n : ℤ) ^ 2 + 112 * (n : ℤ) - 48) * a (n - 1) + 3 * (131 * (n : ℤ) ^ 2 - 391 * (n : ℤ) + 296) * a (n - 2) - 72 * (3 * (n : ℤ) - 7) * (3 * (n : ℤ) - 8) * a (n - 3) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 3 ≤ n → (2 * (n : ℤ) * (2 * (n : ℤ) - 1) * a n + (-71 * (n : ℤ) ^ 2 + 112 * (n : ℤ) - 48) * a (n - 1) + 3 * (131 * (n : ℤ) ^ 2 - 391 * (n : ℤ) + 296) * a (n - 2) - 72 * (3 * (n : ℤ) - 7) * (3 * (n : ℤ) - 8) * a (n - 3) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047098.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a047098_R1
