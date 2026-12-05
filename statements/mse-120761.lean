import Mathlib

/-!
# Σ_{r=1}^{n} C(2n+1, r) = 4^n − 1

The question: what is the easiest way to prove `∑_{r=1}^{n} binom(2n+1, r) = 4^n − 1`? The proof uses that the first half of row `2n + 1` of Pascal's triangle sums to `4^n` and removes the `r = 0` term.

Source: https://math.stackexchange.com/questions/120761
-/

namespace OMA.S_mse_120761

theorem main : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 n, (2 * n + 1).choose r = 4 ^ n - 1 := by
  sorry

end OMA.S_mse_120761
