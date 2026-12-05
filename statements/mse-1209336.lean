import Mathlib

/-!
# The Fibonacci numbers F_(3n) are even

The question asks to prove by induction that the Fibonacci numbers `F_{3n}` are even for every `n ∈ ℕ`, with `F_0 = 0`, `F_1 = 1` (Mathlib `Nat.fib`).

Source: https://math.stackexchange.com/questions/1209336
-/

namespace OMA.S_mse_1209336

theorem main : ∀ n : ℕ, Even (Nat.fib (3 * n)) := by
  sorry

end OMA.S_mse_1209336
