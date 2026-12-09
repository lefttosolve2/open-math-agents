import Mathlib

/-!
# The k-th derivative of 1/x is (−1)ᵏ k! x^(−(k+1))

The question: for `f(x) = x⁻¹`, prove by induction that `f⁽ᵏ⁾(x) = (−1)ᵏ·k!·x^(−(k+1))` for all `k ≥ 1`. Stated for every `k` (the case `k = 0` also holds) at every real `x ≠ 0`, with `deriv^[k]` the `k`-th derivative. Writing `x⁻¹ = x^(−1)`, the `k`-th derivative is `∏_{i<k}(−1 − i)·x^(−1−k)`, and the product is `(−1)ᵏ k!` by induction on `k`.

Source: https://math.stackexchange.com/questions/1184685
-/

namespace OMA.S_mse_1184685

theorem main : ∀ k : ℕ, ∀ x : ℝ, x ≠ 0 → deriv^[k] (fun y : ℝ => y⁻¹) x = (-1) ^ k * (Nat.factorial k : ℝ) * x ^ (-((k : ℤ) + 1)) := by
  sorry

end OMA.S_mse_1184685
