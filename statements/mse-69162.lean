import Mathlib

/-!
# Product of the first n odd numbers is (2n)!/(2^n n!)

The question asks to prove `∏_{i=1}^{n} (2i - 1) = (2n)!/(2ⁿ n!)`.
Formalized here over `ℕ` for every `n` (the division is exact).

Source: https://math.stackexchange.com/questions/69162
-/

namespace OMA.S_mse_69162

theorem main : ∀ n : ℕ, (∏ i ∈ Finset.Icc 1 n, (2 * i - 1)) = Nat.factorial (2 * n) / (2 ^ n * Nat.factorial n) := by
  sorry

end OMA.S_mse_69162
