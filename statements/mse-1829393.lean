import Mathlib

/-!
# f₂ + f₄ + ⋯ + f₂ₙ = f₂ₙ₊₁ − 1 for the Fibonacci numbers

The question: with `f₁ = f₂ = 1`, `fₙ₊₂ = fₙ₊₁ + fₙ`, prove `f₂ + f₄ + ⋯ + f₂ₙ = f₂ₙ₊₁ − 1` by induction, and check the inductive step. `Nat.fib` has the same values (`fib 1 = fib 2 = 1`); the identity is stated for every `n` (for `n = 0` both sides are `0`). The step is `f₂ₙ₊₁ + f₂ₙ₊₂ = f₂ₙ₊₃`.

Source: https://math.stackexchange.com/questions/1829393
-/

namespace OMA.S_mse_1829393

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, Nat.fib (2 * k) = Nat.fib (2 * n + 1) - 1 := by
  sorry

end OMA.S_mse_1829393
