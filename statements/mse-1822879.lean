import Mathlib

/-!
# 1/2 + 2/2^2 + ... + n/2^n = 2 - (n+2)/2^n

The question asks to prove `1/2 + 2/2^2 + 3/2^3 + ... + n/2^n = 2 - (n+2)/2^n`.
Formalized here for every natural `n` (the case `n = 0` is the empty sum `0 = 2 - 2/1`), with real values.

Source: https://math.stackexchange.com/questions/1822879
-/

namespace OMA.S_mse_1822879

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / 2 ^ k = 2 - ((n : ℝ) + 2) / 2 ^ n := by
  sorry

end OMA.S_mse_1822879
