import Mathlib

/-!
# Half a sum of products equals a sum of squares

The question asks to show that (1/2) times the sum over i from 1 to n of (n+1-i)(n+i) equals the sum of i^2 for i from 1 to n.
Formalized here: for every natural number n, half the rational sum over i = 1, …, n of (n+1-i)(n+i) equals the sum over i = 1, …, n of i^2.

Source: https://math.stackexchange.com/questions/1726195
-/

namespace OMA.S_mse_1726195

theorem main : ∀ n : ℕ, (1 / 2 : ℚ) * ∑ i ∈ Finset.Icc 1 n, ((n : ℚ) + 1 - i) * ((n : ℚ) + i) =
    ∑ i ∈ Finset.Icc 1 n, (i : ℚ) ^ 2 := by
  sorry

end OMA.S_mse_1726195
