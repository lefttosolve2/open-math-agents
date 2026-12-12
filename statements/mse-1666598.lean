import Mathlib

/-!
# Fibonacci from Lucas: F_n = (L_{n-1} + L_{n+1}) / 5

The question asks to prove `F_n = (L_{n-1} + L_{n+1}) / 5`, where `F_n` is the `n`th Fibonacci number and `L_n` the `n`th Lucas number.
Formalized here with Mathlib's `Nat.fib` and the Lucas numbers given by `L_0 = 2`, `L_1 = 1`, `L_{n+2} = L_{n+1} + L_n`, as `5 F_n = L_{n-1} + L_{n+1}` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1666598
-/

namespace OMA.S_mse_1666598

theorem main : ∀ L : ℕ → ℤ, L 0 = 2 → L 1 = 1 → (∀ n, L (n + 2) = L (n + 1) + L n) → ∀ n, 1 ≤ n → 5 * (Nat.fib n : ℤ) = L (n - 1) + L (n + 1) := by
  sorry

end OMA.S_mse_1666598
