import OMAStatements.S_oeis_a075125
import Mathlib

/-! # Reduction oeis-a075125.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a075125_R1

open OMA.S_oeis_a075125

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 100 → ((-4 * (n : ℚ) ^ 3 + 48 * (n : ℚ) ^ 2 - 179 * (n : ℚ) + 198) * a n + (8 * (n : ℚ) ^ 3 - 108 * (n : ℚ) ^ 2 + 472 * (n : ℚ) - 660) * a (n - 1) + (4 * (n : ℚ) ^ 3 - 60 * (n : ℚ) ^ 2 + 317 * (n : ℚ) - 582) * a (n - 2) + (8 * (n : ℚ) ^ 3 - 132 * (n : ℚ) ^ 2 + 688 * (n : ℚ) - 1134) * a (n - 3) + (-4 * (n : ℚ) ^ 3 + 72 * (n : ℚ) ^ 2 - 383 * (n : ℚ) + 630) * a (n - 4) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 5 ≤ n → ((-4 * (n : ℚ) ^ 3 + 48 * (n : ℚ) ^ 2 - 179 * (n : ℚ) + 198) * a n + (8 * (n : ℚ) ^ 3 - 108 * (n : ℚ) ^ 2 + 472 * (n : ℚ) - 660) * a (n - 1) + (4 * (n : ℚ) ^ 3 - 60 * (n : ℚ) ^ 2 + 317 * (n : ℚ) - 582) * a (n - 2) + (8 * (n : ℚ) ^ 3 - 132 * (n : ℚ) ^ 2 + 688 * (n : ℚ) - 1134) * a (n - 3) + (-4 * (n : ℚ) ^ 3 + 72 * (n : ℚ) ^ 2 - 383 * (n : ℚ) + 630) * a (n - 4) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075125.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a075125_R1
