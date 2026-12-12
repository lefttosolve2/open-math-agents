import Mathlib

/-!
# If A³ = B⁵ = I and AB = BA, then A + B is invertible

The question: real `n × n` matrices with `A³ = B⁵ = I` and `AB = BA`; prove `A + B` is invertible. If `(A + B)v = 0` then `Av = −Bv`, and commuting gives `Aᵏv = (−B)ᵏv`; at `k = 3`, `B³v = −v`. Then `Bv = B⁶v = B³(B³v) = v`, so `B³v = v = −v` and `v = 0`.

Source: https://math.stackexchange.com/questions/1767411
-/

namespace OMA.S_mse_1767411

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A ^ 3 = 1 → B ^ 5 = 1 → A * B = B * A → IsUnit (A + B) := by
  sorry

end OMA.S_mse_1767411
