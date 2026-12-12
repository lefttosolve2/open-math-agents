import Mathlib

/-!
# F_{2n}² = F_{2n+2}·F_{2n−2} + 1

The question: prove the Fibonacci identity `F_{2n}² = F_{2n+2}·F_{2n−2} + 1` (for `n ≥ 1`, with `F₀ = 0, F₁ = 1`).

Source: https://math.stackexchange.com/questions/1332354
-/

namespace OMA.S_mse_1332354

theorem main : ∀ n : ℕ, 1 ≤ n → Nat.fib (2 * n) ^ 2 = Nat.fib (2 * n + 2) * Nat.fib (2 * n - 2) + 1 := by
  sorry

end OMA.S_mse_1332354
