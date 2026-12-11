import Mathlib

/-!
# (n+1)^3 is never n^3 + (n-1)^3 for a positive integer n

The question asks to prove by contradiction that `(n+1)^3 ≠ n^3 + (n-1)^3` for three consecutive positive integers `n-1, n, n+1`.
Formalized here for integers `n > 0`.

Source: https://math.stackexchange.com/questions/900405
-/

namespace OMA.S_mse_900405

theorem main : ∀ n : ℤ, 0 < n → (n + 1) ^ 3 ≠ n ^ 3 + (n - 1) ^ 3 := by
  sorry

end OMA.S_mse_900405
