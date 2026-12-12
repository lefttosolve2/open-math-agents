import Mathlib

/-!
# The kn-th root of a^(km) equals the n-th root of a^m

The question asks: for `a > 0`, prove that the `kn`-th root of `a^{km}` equals the `n`-th root of `a^m`.
Formalized here for natural `k, n ≥ 1` and natural `m`, with roots written as real powers `x^(1/r)`.

Source: https://math.stackexchange.com/questions/2628312
-/

namespace OMA.S_mse_2628312

theorem main : ∀ (a : ℝ) (k n m : ℕ), 0 < a → 0 < k → 0 < n → (a ^ (k * m)) ^ ((1 : ℝ) / (k * n)) = (a ^ m) ^ ((1 : ℝ) / n) := by
  sorry

end OMA.S_mse_2628312
