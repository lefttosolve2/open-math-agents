import Mathlib

/-!
# Telescoping sum 1/(1*3) + 1/(3*5) + ... = n/(2n+1)

The question asks for a proof that `1/(1·3) + 1/(3·5) + … + 1/((2n-1)(2n+1)) = n/(2n+1)`.
Formalized here: that identity in the rationals, for every natural number `n`.

Source: https://math.stackexchange.com/questions/661701
-/

namespace OMA.S_mse_661701

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 : ℚ) / ((2 * i + 1) * (2 * i + 3)) = n / (2 * n + 1) := by
  sorry

end OMA.S_mse_661701
