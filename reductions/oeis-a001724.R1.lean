import OMAStatements.S_oeis_a001724
import Mathlib

/-! # Reduction oeis-a001724.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a001724_R1

open OMA.S_oeis_a001724

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 100 → (a n + 5 * (-(n : ℤ) - 6) * a (n - 1) + 5 * (2 * (n : ℤ) ^ 2 + 22 * n + 61) * a (n - 2) - 5 * ((n : ℤ) + 5) * (2 * (n : ℤ) ^ 2 + 20 * n + 51) * a (n - 3) + (5 * (n : ℤ) ^ 4 + 90 * (n : ℤ) ^ 3 + 610 * (n : ℤ) ^ 2 + 1845 * n + 2101) * a (n - 4) - ((n : ℤ) + 4) ^ 5 * a (n - 5) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 5 ≤ n → (a n + 5 * (-(n : ℤ) - 6) * a (n - 1) + 5 * (2 * (n : ℤ) ^ 2 + 22 * n + 61) * a (n - 2) - 5 * ((n : ℤ) + 5) * (2 * (n : ℤ) ^ 2 + 20 * n + 51) * a (n - 3) + (5 * (n : ℤ) ^ 4 + 90 * (n : ℤ) ^ 3 + 610 * (n : ℤ) ^ 2 + 1845 * n + 2101) * a (n - 4) - ((n : ℤ) + 4) ^ 5 * a (n - 5) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001724.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a001724_R1
