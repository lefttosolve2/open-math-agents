import Mathlib

/-!
# C(2n, n)/(n + 1) = ∏_{i=2}^{n} 2(2i − 1)/(i + 1)

The question asks how to prove the closed form `C(2n, n) · 1/(n + 1) = ∏_{i=2}^{n} 2(2i − 1)/(i + 1)` for the Catalan numbers.
Formalized here over `ℚ` for every natural `n` (the empty product is `1`).

Source: https://math.stackexchange.com/questions/627026
-/

namespace OMA.S_mse_627026

theorem main : ∀ n : ℕ, (((2 * n).choose n : ℕ) : ℚ) / ((n : ℚ) + 1) = ∏ i ∈ Finset.Icc 2 n, (2 * (2 * (i : ℚ) - 1)) / ((i : ℚ) + 1) := by
  sorry

end OMA.S_mse_627026
