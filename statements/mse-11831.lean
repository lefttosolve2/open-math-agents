import Mathlib

/-!
# The telescoping sum of 1/(k(k+1))

The question asks for a proof by induction that `1/(1·2) + 1/(2·3) + ... + 1/(n(n+1)) = n/(n+1)`.
Formalized here: over the rationals, for every natural number `n`.

Source: https://math.stackexchange.com/questions/11831
-/

namespace OMA.S_mse_11831

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℚ) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) = (n : ℚ) / ((n : ℚ) + 1) := by
  sorry

end OMA.S_mse_11831
