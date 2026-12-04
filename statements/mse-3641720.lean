import Mathlib

/-!
# sum_(i=1)^n 2^(i-1) 3^(n-i) = 3^n - 2^n

The question asks to prove `∑_{i=1}^{n} 2^{i-1} 3^{n-i} = 3^n - 2^n`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/3641720
-/

namespace OMA.S_mse_3641720

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, 2 ^ (i - 1) * 3 ^ (n - i) = 3 ^ n - 2 ^ n := by
  sorry

end OMA.S_mse_3641720
