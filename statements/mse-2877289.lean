import Mathlib

/-!
# x₁ = a^{1/k}, xₙ₊₁ = (a/xₙ)^{1/k} gives xₙ = a^{(1 − (−1/k)ⁿ)/(k + 1)}

The question: given `a > 0`, `x₁ = a^{1/k}` and `xₙ₊₁ = (a/xₙ)^{1/k}`, prove that `xₙ = a^{(1 − (−k)^{−n})/(k + 1)}`. Here `k` is a positive integer and the exponent is written with `(−k)^{−n} = (−1/k)ⁿ`. By induction: `a/a^{e} = a^{1−e}`, and `(1 − e)/k` with `e = (1 − (−1/k)ⁿ)/(k + 1)` equals `(1 − (−1/k)ⁿ⁺¹)/(k + 1)`.

Source: https://math.stackexchange.com/questions/2877289
-/

namespace OMA.S_mse_2877289

theorem main : ∀ (k : ℕ) (a : ℝ) (x : ℕ → ℝ), 1 ≤ k → 0 < a → x 1 = a ^ (1 / (k : ℝ)) → (∀ n, 1 ≤ n → x (n + 1) = (a / x n) ^ (1 / (k : ℝ))) → ∀ n, 1 ≤ n → x n = a ^ ((1 - (-1 / (k : ℝ)) ^ n) / ((k : ℝ) + 1)) := by
  sorry

end OMA.S_mse_2877289
