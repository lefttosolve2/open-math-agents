import OMAStatements.S_oeis_a005562
import Mathlib

/-! # Reduction oeis-a005562.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a005562_R1

open OMA.S_oeis_a005562

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 100 → (((n : ℚ) - 3) * (n - 4) * (2 * n + 1) * (n + 7) * (n + 6) * a n - 4 * n * (n + 1) * (2 * (n : ℚ) ^ 2 + 4 * n + 51) * a (n - 1) - 16 * (n : ℚ) ^ 2 * (n - 1) * (2 * n + 3) * (n + 1) * a (n - 2) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 6 ≤ n → (((n : ℚ) - 3) * (n - 4) * (2 * n + 1) * (n + 7) * (n + 6) * a n - 4 * n * (n + 1) * (2 * (n : ℚ) ^ 2 + 4 * n + 51) * a (n - 1) - 16 * (n : ℚ) ^ 2 * (n - 1) * (2 * n + 3) * (n + 1) * a (n - 2) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005562.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a005562_R1
