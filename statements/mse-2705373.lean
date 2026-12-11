import Mathlib

/-!
# 125 divides F_{125 n}

The question asks for the easiest way to prove that `F_{125 n}` is divisible by `125`, for the
Fibonacci numbers `F_1 = F_2 = 1`. Formalized here with Mathlib's `Nat.fib`.

Source: https://math.stackexchange.com/questions/2705373
-/

namespace OMA.S_mse_2705373

theorem main : ∀ n : ℕ, 125 ∣ Nat.fib (125 * n) := by
  sorry

end OMA.S_mse_2705373
