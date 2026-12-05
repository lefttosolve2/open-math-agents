import Mathlib

/-!
# f(0) = 0, f(n+1) = f(n) + 1/2^n gives f(n) = 2 - 2^(1-n)

The question asks to solve `f(0) = 0`, `f(n+1) = f(n) + 1/2ⁿ`, with the guessed answer `f(n) = 2 - 2^{1-n}`.
Formalized here for a real sequence, with `2^{1-n}` written as `2/2ⁿ`: `f(n) = 2 - 2/2ⁿ` for every `n`.

Source: https://math.stackexchange.com/questions/2002236
-/

namespace OMA.S_mse_2002236

theorem main : ∀ f : ℕ → ℝ, f 0 = 0 → (∀ n : ℕ, f (n + 1) = f n + 1 / 2 ^ n) → ∀ n : ℕ, f n = 2 - 2 / 2 ^ n := by
  sorry

end OMA.S_mse_2002236
