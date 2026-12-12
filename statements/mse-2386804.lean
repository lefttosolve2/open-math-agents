import Mathlib

/-!
# A Fibonacci number is even exactly when its index is a multiple of 3

The question: prove that every third Fibonacci number is even, as the list `0, 1, 1, 2, 3, 5, 8, …` suggests. Stated with `F₀ = 0`, as "`Fₙ` is even if and only if `3 ∣ n`", so the even terms are exactly every third one. `Fₙ₊₃ = 2Fₙ₊₁ + Fₙ` has the parity of `Fₙ`, and `F₀, F₁, F₂ = 0, 1, 1`.

Source: https://math.stackexchange.com/questions/2386804
-/

namespace OMA.S_mse_2386804

theorem main : ∀ n : ℕ, Even (Nat.fib n) ↔ 3 ∣ n := by
  sorry

end OMA.S_mse_2386804
