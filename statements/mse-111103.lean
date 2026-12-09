import Mathlib

/-!
# sum_(i=1)^n (3i-1)^2 = n(6n^2+3n-1)/2

The question asks to prove by induction that, for all integers `n ≥ 1`, `∑_{i=1}^{n} (3i-1)^2 = (1/2) n (6n^2 + 3n - 1)`.
Formalized here for natural `n ≥ 1`, evaluated in the rationals.

Source: https://math.stackexchange.com/questions/111103
-/

namespace OMA.S_mse_111103

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, (3 * (i : ℚ) - 1) ^ 2 = 1 / 2 * (n : ℚ) * (6 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 1) := by
  sorry

end OMA.S_mse_111103
