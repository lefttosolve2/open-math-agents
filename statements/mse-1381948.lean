import Mathlib

/-!
# 1/(2^n+1) + 1/(2^n+2) + ... + 1/2^(n+1) >= 1/2 for n >= 1

The question asks to show that `1/(2^n+1) + 1/(2^n+2) + ⋯ + 1/2^{n+1} ≥ 1/2` for all `n ≥ 1`.
Formalized here as the sum of `1/(2^n + k)` over natural `k = 1, …, 2^n`, in the rationals, for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1381948
-/

namespace OMA.S_mse_1381948

theorem main : ∀ n : ℕ, 1 ≤ n → (1 : ℚ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (1 : ℚ) / (2 ^ n + (k : ℚ)) := by
  sorry

end OMA.S_mse_1381948
