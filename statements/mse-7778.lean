import Mathlib

/-!
# C(2n, n) = 2ⁿ · 1·3·5⋯(2n − 1) / n!

The question: prove `C(2n, n) = 2ⁿ · (1 · 3 · 5 ⋯ (2n − 1)) / n!`. The odd product is `∏_{i<n} (2i + 1)`, and the identity is stated in `ℚ`. By induction with `(n + 1)·C(2n + 2, n + 1) = 2(2n + 1)·C(2n, n)`, `C(2n, n)·n! = 2ⁿ ∏_{i<n} (2i + 1)`.

Source: https://math.stackexchange.com/questions/7778
-/

namespace OMA.S_mse_7778

theorem main : ∀ n : ℕ, (((2 * n).choose n : ℕ) : ℚ) = 2 ^ n * (∏ i ∈ Finset.range n, (2 * (i : ℚ) + 1)) / (Nat.factorial n : ℚ) := by
  sorry

end OMA.S_mse_7778
