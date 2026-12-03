import Mathlib

/-!
# Explicit form of U(n+1) = (2/3) U(n) - 1 with U(0) = 2

The question asks for an explicit expression of `U_n` given `U_{n+1} = (2/3) U_n - 1` and `U_0 = 2`.
Formalized here: for such a rational sequence, `U n = 5 (2/3)^n - 3` for every `n`.

Source: https://math.stackexchange.com/questions/2324302
-/

namespace OMA.S_mse_2324302

theorem main : ∀ U : ℕ → ℚ, U 0 = 2 → (∀ n, U (n + 1) = 2 / 3 * U n - 1) → ∀ n, U n = 5 * (2 / 3) ^ n - 3 := by
  sorry

end OMA.S_mse_2324302
