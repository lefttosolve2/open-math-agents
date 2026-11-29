import OMAStatements.S_oeis_a000181
import Mathlib

/-! # Reduction oeis-a000181.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a000181_R1

open OMA.S_oeis_a000181

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n ≤ 100 → (3 * (2111 * (n : ℚ) - 8303) * ((n : ℚ) - 4) * (-9 + 2 * (n : ℚ)) ^ 2 * a n - ((n : ℚ) - 3) * (25332 * (n : ℚ) ^ 4 - 377236 * (n : ℚ) ^ 3 + 1898681 * (n : ℚ) ^ 2 - 3320738 * (n : ℚ) + 484000) * a (n - 1) - 2 * ((n : ℚ) - 4) * (12140 * (n : ℚ) ^ 4 - 118152 * (n : ℚ) ^ 3 + 337063 * (n : ℚ) ^ 2 - 377436 * (n : ℚ) + 225720) * a (n - 2) + (1052 * (n : ℚ) ^ 5 - 40656 * (n : ℚ) ^ 4 + 266063 * (n : ℚ) ^ 3 - 549153 * (n : ℚ) ^ 2 + 49850 * (n : ℚ) + 655200) * a (n - 3) + (263 * (n : ℚ) + 640) * ((n : ℚ) - 3) * (-7 + 2 * (n : ℚ)) ^ 2 * a (n - 4) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 8 ≤ n → (3 * (2111 * (n : ℚ) - 8303) * ((n : ℚ) - 4) * (-9 + 2 * (n : ℚ)) ^ 2 * a n - ((n : ℚ) - 3) * (25332 * (n : ℚ) ^ 4 - 377236 * (n : ℚ) ^ 3 + 1898681 * (n : ℚ) ^ 2 - 3320738 * (n : ℚ) + 484000) * a (n - 1) - 2 * ((n : ℚ) - 4) * (12140 * (n : ℚ) ^ 4 - 118152 * (n : ℚ) ^ 3 + 337063 * (n : ℚ) ^ 2 - 377436 * (n : ℚ) + 225720) * a (n - 2) + (1052 * (n : ℚ) ^ 5 - 40656 * (n : ℚ) ^ 4 + 266063 * (n : ℚ) ^ 3 - 549153 * (n : ℚ) ^ 2 + 49850 * (n : ℚ) + 655200) * a (n - 3) + (263 * (n : ℚ) + 640) * ((n : ℚ) - 3) * (-7 + 2 * (n : ℚ)) ^ 2 * a (n - 4) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000181.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a000181_R1
