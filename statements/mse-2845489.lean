import Mathlib

/-!
# sum_(i=1)^n 3i(i+4) = n(n+1)(2n+13)/2

The question asks to prove by induction that `∑_{i=1}^{n} 3i(i+4) = n(n+1)(2n+13)/2`.
Formalized here for every natural `n`, evaluated in the rationals.

Source: https://math.stackexchange.com/questions/2845489
-/

namespace OMA.S_mse_2845489

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, 3 * (i : ℚ) * ((i : ℚ) + 4) = (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 13) / 2 := by
  sorry

end OMA.S_mse_2845489
