import Mathlib

/-!
# A 3 × 3 magic square on 1, …, 9 has 5 in the middle

The question: prove that a `3 × 3` magic square must have `5` in its middle cell. Formalized for the entries `1, …, 9` each used once (a permutation of `[1, …, 9]`) with all rows, columns and both diagonals summing to the same `S`. The rows give `3S = 45`; the middle row, middle column and two diagonals together count every cell once and the center three extra times, so `4S = 45 + 3e` and `e = 5`.

Source: https://math.stackexchange.com/questions/636633
-/

namespace OMA.S_mse_636633

theorem main : ∀ (a b c d e f g h i S : ℕ), [a, b, c, d, e, f, g, h, i].Perm [1, 2, 3, 4, 5, 6, 7, 8, 9] → a + b + c = S → d + e + f = S → g + h + i = S → a + d + g = S → b + e + h = S → c + f + i = S → a + e + i = S → c + e + g = S → e = 5 := by
  sorry

end OMA.S_mse_636633
