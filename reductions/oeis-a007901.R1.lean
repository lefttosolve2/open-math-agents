import OMAStatements.S_oeis_a007901
import Mathlib

/-! # Reduction oeis-a007901.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a007901_R1

open OMA.S_oeis_a007901

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n ≤ 100 → (((n : ℤ) - 3) * ((n : ℤ) - 8) * a n + (-11 * (n : ℤ) ^ 2 + 127 * n - 324) * a (n - 1) + 42 * ((n : ℤ) ^ 2 - 12 * n + 34) * a (n - 2) + (-65 * (n : ℤ) ^ 2 + 799 * n - 2400) * a (n - 3) + 18 * ((n : ℤ) - 6) * (2 * (n : ℤ) - 13) * a (n - 4) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 8 ≤ n → (((n : ℤ) - 3) * ((n : ℤ) - 8) * a n + (-11 * (n : ℤ) ^ 2 + 127 * n - 324) * a (n - 1) + 42 * ((n : ℤ) ^ 2 - 12 * n + 34) * a (n - 2) + (-65 * (n : ℤ) ^ 2 + 799 * n - 2400) * a (n - 3) + 18 * ((n : ℤ) - 6) * (2 * (n : ℤ) - 13) * a (n - 4) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007901.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a007901_R1
