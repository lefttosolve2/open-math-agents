import Mathlib

/-!
# OEIS A038360

Ranks of certain relations among Euler sums of weight `n`.
Conjecture: apart from offset, the same as A216714.
-/

namespace OMA.S_oeis_a038360

def a (n : ℕ) : ℕ :=
  ([1, 3, 6, 14, 29, 60, 123, 249, 503, 1012, 2032, 4075, 8164,
    16347, 32719, 65471, 130986, 262030, 524137, 1048376, 2096887,
    4193953, 8388143, 16776600, 33553616, 67107783, 134216296,
    268433559, 536868399, 1073738495, 2147479238] : List ℕ).getD (n - 3) 0

def b (n : ℕ) : ℕ := a n

theorem main : ∀ n : ℕ, 3 ≤ n → n ≤ 33 → a n = b n := by
  sorry

end OMA.S_oeis_a038360
