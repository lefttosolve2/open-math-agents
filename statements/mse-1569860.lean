import Mathlib

/-!
# Sum of a(1..n) for a(n) = a(n−1) + n is n(n+1)(n+2)/6

The question asks for a formula for `a(1) + ⋯ + a(n)` where `a(1) = 1` and `a(n) = a(n−1) + n`; the answer is `n(n+1)(n+2)/6`.
Formalized here for any `a : ℕ → ℕ` with those two properties (for `n ≥ 2`), with natural division on the right (it is exact).

Source: https://math.stackexchange.com/questions/1569860
-/

namespace OMA.S_mse_1569860

theorem main : ∀ a : ℕ → ℕ, a 1 = 1 → (∀ n, 2 ≤ n → a n = a (n - 1) + n) → ∀ n, ∑ k ∈ Finset.Icc 1 n, a k = n * (n + 1) * (n + 2) / 6 := by
  sorry

end OMA.S_mse_1569860
