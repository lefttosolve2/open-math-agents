import Mathlib

/-!
# The functions ℤ → ℤ with f(m + f(n)) = f(m) + n are n ↦ n and n ↦ −n

The question (South African Mathematics Olympiad 1997): find all `f : ℤ → ℤ` with `f(m + f(n)) = f(m) + n` for all integers `m, n`. The answer is `f(n) = n` and `f(n) = −n`. Such `f` is injective, `f(0) = 0`, `f(f(n)) = n`, so `f` is additive, `f(n) = n·f(1)` and `f(1)² = 1`; both functions satisfy the equation.

Source: https://math.stackexchange.com/questions/335081
-/

namespace OMA.S_mse_335081

theorem main : ∀ f : ℤ → ℤ, (∀ m n : ℤ, f (m + f n) = f m + n) ↔ ((∀ n, f n = n) ∨ (∀ n, f n = -n)) := by
  sorry

end OMA.S_mse_335081
