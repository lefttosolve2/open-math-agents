import Mathlib

/-!
# Closed form of 1^2 - 2^2 + 3^2 - ... + (-1)^(n-1) n^2

The question asks for a general formula for `1² - 2² + 3² - 4² + ⋯ + (-1)^{n-1}n²`.
Formalized here over `ℚ`, with `(-1)^{k-1}` written as `(-1)^{k+1}`: the sum equals `(-1)^{n+1}·n(n+1)/2` for every `n`.

Source: https://math.stackexchange.com/questions/1859620
-/

namespace OMA.S_mse_1859620

theorem main : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k + 1) * k ^ 2) = (-1) ^ (n + 1) * (n * (n + 1) / 2) := by
  sorry

end OMA.S_mse_1859620
