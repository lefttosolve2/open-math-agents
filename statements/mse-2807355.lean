import Mathlib

/-!
# Sum of k 2^k for k = 1..n

The question asks for an easy way to compute `∑ n·2^n` (for `n` from `1` to `9`).
Formalized here as the closed form for every upper limit `n`: `∑_{k=1}^{n} k·2^k = (n-1)·2^{n+1} + 2` (which gives `8194` at `n = 9`).

Source: https://math.stackexchange.com/questions/2807355
-/

namespace OMA.S_mse_2807355

theorem main : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (k : ℤ) * 2 ^ k) = ((n : ℤ) - 1) * 2 ^ (n + 1) + 2 := by
  sorry

end OMA.S_mse_2807355
