import Mathlib

/-!
# T(1) = 1, T(n) = T(n - 1) + (2n - 1) gives T(n) = n²

The question: find the exact solution of `T(1) = 1`, `T(n) = T(n - 1) + (2n - 1)`, and prove it by induction. Answer: `T(n) = n²` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1425950
-/

namespace OMA.S_mse_1425950

theorem main : ∀ T : ℕ → ℤ, T 1 = 1 → (∀ n : ℕ, 2 ≤ n → T n = T (n - 1) + (2 * (n : ℤ) - 1)) → ∀ n : ℕ, 1 ≤ n → T n = (n : ℤ) ^ 2 := by
  sorry

end OMA.S_mse_1425950
