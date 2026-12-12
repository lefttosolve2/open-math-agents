import Mathlib

/-!
# Sum of 2^i for i < n equals 2^n - 1

The question asks for a proof that `∑_{i=0}^{n-1} 2^i = 2ⁿ − 1`.
Formalized here: for every `n`, `∑_{i<n} 2^i = 2^n - 1` in `ℤ`.

Source: https://math.stackexchange.com/questions/551950
-/

namespace OMA.S_mse_551950

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℤ) ^ i = 2 ^ n - 1 := by
  sorry

end OMA.S_mse_551950
