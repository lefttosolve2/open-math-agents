import Mathlib

/-!
# The partial sum of 1/(r(r+1))

The question asks for the partial sum of `∑ 1/(r(r+1))`.
Formalized here: `∑_{r=1}^n 1/(r(r+1)) = n/(n+1)` in the rationals, with the sum indexed from `0` to `n - 1`.

Source: https://math.stackexchange.com/questions/7136
-/

namespace OMA.S_mse_7136

theorem main : ∀ n : ℕ, ∑ r ∈ Finset.range n, (1 : ℚ) / (((r : ℚ) + 1) * ((r : ℚ) + 2)) = (n : ℚ) / ((n : ℚ) + 1) := by
  sorry

end OMA.S_mse_7136
