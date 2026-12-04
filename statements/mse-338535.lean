import Mathlib

/-!
# f(1) + 4f(2) + ... + n^2 f(n) = n^3 f(n) with f(1) = 2013 gives f(2013) = 1/2013

The question asks: if `f(1) + 2^2 f(2) + ... + n^2 f(n) = n^3 f(n)` for all positive integers `n` and `f(1) = 2013`, find `f(2013)`.
Formalized here for `f : ℕ → ℝ`, the sum written as `∑_{i < n} (i+1)^2 f(i+1)`, with the value `1/2013`.

Source: https://math.stackexchange.com/questions/338535
-/

namespace OMA.S_mse_338535

theorem main : ∀ f : ℕ → ℝ, f 1 = 2013 → (∀ n, 1 ≤ n → ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 * f (i + 1) = (n : ℝ) ^ 3 * f n) → f 2013 = 1 / 2013 := by
  sorry

end OMA.S_mse_338535
