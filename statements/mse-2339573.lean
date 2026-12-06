import Mathlib

/-!
# For even n = 2m ≥ 2, the minimum of sinⁿx + cosⁿx is 1/2^{n/2−1}

The question: show that for even `n` the minimum value of `sinⁿ(x) + cosⁿ(x)` is `1/2^{n/2 − 1}`. Written with `n = 2m`, `m ≥ 1`: the value is at least `1/2^{m−1}` for every real `x`, and equals it at `x = π/4`. With `a = sin²x`, `b = cos²x`, `a + b = 1` and `(a + b)^m ≤ 2^{m−1}(a^m + b^m)`.

Source: https://math.stackexchange.com/questions/2339573
-/

namespace OMA.S_mse_2339573

theorem main : ∀ m : ℕ, 1 ≤ m → (∀ x : ℝ, 1 / 2 ^ (m - 1) ≤ Real.sin x ^ (2 * m) + Real.cos x ^ (2 * m)) ∧ ∃ x : ℝ, Real.sin x ^ (2 * m) + Real.cos x ^ (2 * m) = 1 / 2 ^ (m - 1) := by
  sorry

end OMA.S_mse_2339573
