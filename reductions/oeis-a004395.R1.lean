import OMAStatements.S_oeis_a004395
import Mathlib

/-! # Reduction oeis-a004395.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a004395_R1

open OMA.S_oeis_a004395

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 100 → (243 * a n - 216 * a (n - 1) + 54 * (-2 * (n : ℤ) + 3) * a (n - 2) + 6 * (-12 * (n : ℤ) ^ 3 + 60 * (n : ℤ) ^ 2 - 87 * n + 28) * a (n - 3) + 4 * (2 * (n : ℤ) - 5) * (2 * (n : ℤ) - 7) * ((n : ℤ) - 3) * a (n - 4) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 4 ≤ n → (243 * a n - 216 * a (n - 1) + 54 * (-2 * (n : ℤ) + 3) * a (n - 2) + 6 * (-12 * (n : ℤ) ^ 3 + 60 * (n : ℤ) ^ 2 - 87 * n + 28) * a (n - 3) + 4 * (2 * (n : ℤ) - 5) * (2 * (n : ℤ) - 7) * ((n : ℤ) - 3) * a (n - 4) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004395.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a004395_R1
