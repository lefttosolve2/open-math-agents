import Mathlib

/-!
# Closed form of the sum of 3^(j+1) for j = 1 to n

The question asks for a closed form of `∑_{j=1}^n 3^{j+1}`.
Formalized here over the rationals with the closed form `(3^{n+2} - 9)/2`.

Source: https://math.stackexchange.com/questions/1989291
-/

namespace OMA.S_mse_1989291

theorem main : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (3 : ℚ) ^ (j + 1) = (3 ^ (n + 2) - 9) / 2 := by
  sorry

end OMA.S_mse_1989291
