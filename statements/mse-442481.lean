import Mathlib

/-!
# T(n) = 3T(n - 1) + 1 with T(0) = 2 gives T(n) = (5 · 3^n - 1)/2

The question asks to solve the recurrence `T(n) = 3T(n - 1) + 1` with `T(0) = 2`. The solution is `T(n) = (5 · 3^n - 1)/2`, stated as `2 T(n) = 5 · 3^n - 1` for an integer-valued `T`.

Source: https://math.stackexchange.com/questions/442481
-/

namespace OMA.S_mse_442481

theorem main : ∀ T : ℕ → ℤ, T 0 = 2 → (∀ n, T (n + 1) = 3 * T n + 1) → ∀ n, 2 * T n = 5 * 3 ^ n - 1 := by
  sorry

end OMA.S_mse_442481
