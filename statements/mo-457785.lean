import Mathlib

namespace OMA.S_mo_457785

/-!
MathOverflow 457785: Most elementary proof showing that exponential growth wins against polynomial growth
https://mathoverflow.net/questions/457785

For every natural number `k`, eventually `2^n > n^k`, i.e., there exists `N` such that
`n ^ k < 2 ^ n` for all `n ≥ N`.
-/

theorem main :
    ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ k < 2 ^ n := by
  sorry

end OMA.S_mo_457785
