import Mathlib

/-!
# Sum of (n+1-i)(n-i) for i = 1..n equals (n^3 - n)/3

The question asks how to derive `∑_{i=1}^{n} (n+1-i)(n-i) = (n³ - n)/3`.
Formalized here over `ℚ` for every natural `n`.

Source: https://math.stackexchange.com/questions/316734
-/

namespace OMA.S_mse_316734

theorem main : ∀ n : ℕ, (∑ i ∈ Finset.Icc 1 n, ((n : ℚ) + 1 - i) * (n - i)) = ((n : ℚ) ^ 3 - n) / 3 := by
  sorry

end OMA.S_mse_316734
