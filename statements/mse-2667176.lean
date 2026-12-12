import Mathlib

/-!
# L_k² − 5F_k² = 4(−1)^k for Lucas and Fibonacci numbers

The question: prove `L_k² − 5F_k² = 4(−1)^k` for `k ≥ 1`, where `L_k` are the Lucas numbers (`L_0 = 2`, `L_1 = 1`, `L_(n+2) = L_(n+1) + L_n`) and `F_k` the Fibonacci numbers. The proof shows `L_n = 2F_(n+1) − F_n` and uses `F_(n+1)² − F_(n+1)F_n − F_n² = (−1)^n`.

Source: https://math.stackexchange.com/questions/2667176
-/

namespace OMA.S_mse_2667176

theorem main : ∀ L : ℕ → ℤ, L 0 = 2 → L 1 = 1 → (∀ n, L (n + 2) = L (n + 1) + L n) → ∀ k : ℕ, 1 ≤ k → L k ^ 2 - 5 * (Nat.fib k : ℤ) ^ 2 = 4 * (-1) ^ k := by
  sorry

end OMA.S_mse_2667176
