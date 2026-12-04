import Mathlib

/-!
# 1/2 + 1/6 + ... + 1/(n(n+1)) = n/(n+1)

The question asks to prove `1/2 + 1/6 + ⋯ + 1/(n(n+1)) = n/(n+1)` for `n ∈ ℕ`.
Formalized here as a sum over `k = 1, …, n` in the rationals, for every natural `n`.

Source: https://math.stackexchange.com/questions/2161780
-/

namespace OMA.S_mse_2161780

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k * (k + 1)) = n / (n + 1) := by
  sorry

end OMA.S_mse_2161780
