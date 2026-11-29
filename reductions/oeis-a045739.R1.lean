import OMAStatements.S_oeis_a045739
import Mathlib

/-! # Reduction oeis-a045739.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a045739_R1

open OMA.S_oeis_a045739

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 100 → (-8 * ((n : ℚ) - 1) * (42011 * (n : ℚ) - 237357) * (2 * (n : ℚ) - 1) * a n - 2 * (2 * (n : ℚ) - 3) * (168044 * (n : ℚ) ^ 2 + 2298095 * (n : ℚ) - 1588326) * a (n - 1) + 2 * (-8750238 * (n : ℚ) ^ 3 + 268256261 * (n : ℚ) ^ 2 - 1419101561 * (n : ℚ) + 1999934970) * a (n - 2) + 4 * (137297737 * (n : ℚ) ^ 3 - 1755498200 * (n : ℚ) ^ 2 + 7473395243 * (n : ℚ) - 10564858105) * a (n - 3) + 5 * (25384204 * (n : ℚ) ^ 3 - 350504439 * (n : ℚ) ^ 2 + 1587560537 * (n : ℚ) - 2286713022) * a (n - 4) - 25 * ((n : ℚ) - 4) * ((n : ℚ) - 7) * (3362075 * (n : ℚ) - 9824604) * a (n - 5) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 7 ≤ n → (-8 * ((n : ℚ) - 1) * (42011 * (n : ℚ) - 237357) * (2 * (n : ℚ) - 1) * a n - 2 * (2 * (n : ℚ) - 3) * (168044 * (n : ℚ) ^ 2 + 2298095 * (n : ℚ) - 1588326) * a (n - 1) + 2 * (-8750238 * (n : ℚ) ^ 3 + 268256261 * (n : ℚ) ^ 2 - 1419101561 * (n : ℚ) + 1999934970) * a (n - 2) + 4 * (137297737 * (n : ℚ) ^ 3 - 1755498200 * (n : ℚ) ^ 2 + 7473395243 * (n : ℚ) - 10564858105) * a (n - 3) + 5 * (25384204 * (n : ℚ) ^ 3 - 350504439 * (n : ℚ) ^ 2 + 1587560537 * (n : ℚ) - 2286713022) * a (n - 4) - 25 * ((n : ℚ) - 4) * ((n : ℚ) - 7) * (3362075 * (n : ℚ) - 9824604) * a (n - 5) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a045739.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a045739_R1
