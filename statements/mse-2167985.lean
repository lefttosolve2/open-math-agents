import Mathlib

/-!
# If n ≥ 9 is a perfect square, then n − 1 is composite

The question: let `n` be a perfect square with `n ≥ 9`; show that `n − 1` is composite. Composite is stated as `1 < n − 1` and not prime. With `n = k²`, `k ≥ 3` and `n − 1 = (k − 1)(k + 1)` with both factors greater than `1`.

Source: https://math.stackexchange.com/questions/2167985
-/

namespace OMA.S_mse_2167985

theorem main : ∀ n : ℕ, IsSquare n → 9 ≤ n → 1 < n - 1 ∧ ¬ Nat.Prime (n - 1) := by
  sorry

end OMA.S_mse_2167985
