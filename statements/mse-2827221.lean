import Mathlib

/-!
# 1 + (1/1)(1 + (1/2)(1 + ⋯ (1 + (1/n)))) = ∑_{k ≤ n} 1/k!

The question: prove that `1 + (1/1)(1 + (1/2)(1 + (1/3)(⋯(1 + (1/(n−1))(1 + 1/n))⋯))) = 1 + 1/1! + 1/2! + ⋯ + 1/n!`. The nested expression is built from the inside: `N(n) = 1` and `N(k) = 1 + N(k + 1)/(k + 1)` for `k < n`; the left side is `N(0)`. By downward induction `N(k) = k! · ∑_{j=k}^{n} 1/j!`, since `1 + (k + 1)! S/(k + 1) = k!(1/k! + S)`.

Source: https://math.stackexchange.com/questions/2827221
-/

namespace OMA.S_mse_2827221

theorem main : ∀ (n : ℕ) (N : ℕ → ℝ), N n = 1 → (∀ k, k < n → N k = 1 + N (k + 1) / (k + 1)) → N 0 = ∑ k ∈ Finset.range (n + 1), 1 / (Nat.factorial k : ℝ) := by
  sorry

end OMA.S_mse_2827221
