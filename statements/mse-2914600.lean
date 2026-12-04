import Mathlib

/-!
# sum_(i=1)^n i^3 = n^2 (n+1)^2 / 4

The question asks to prove by induction that `∑_{i=1}^{n} i^3 = (1/4) n^2 (n+1)^2`.
Formalized here for every natural `n`, in the rationals.

Source: https://math.stackexchange.com/questions/2914600
-/

namespace OMA.S_mse_2914600

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ 3 = 1 / 4 * (n : ℚ) ^ 2 * ((n : ℚ) + 1) ^ 2 := by
  sorry

end OMA.S_mse_2914600
