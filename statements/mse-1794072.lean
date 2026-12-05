import Mathlib

/-!
# 2^n + 3^n is never a perfect square

The question asks to prove that `2^n + 3^n` is never a perfect square. Formalized for every natural `n` and natural `m`: `2^n + 3^n ≠ m^2`. Odd `n` fails modulo 3, even `n` fails modulo 5.

Source: https://math.stackexchange.com/questions/1794072
-/

namespace OMA.S_mse_1794072

theorem main : ∀ n m : ℕ, 2 ^ n + 3 ^ n ≠ m ^ 2 := by
  sorry

end OMA.S_mse_1794072
