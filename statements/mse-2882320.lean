import Mathlib

/-!
# a_0 = 1, a_{n+1} = 10a_n - 3: a_n = (2·10^n + 1)/3

The question asks for an explicit formula for `a_n` where `a_0 = 1` and `a_{n+1} = 10a_n - 3`.
Formalized here over `ℚ`: `a_n = (2 · 10ⁿ + 1)/3` for every natural `n`.

Source: https://math.stackexchange.com/questions/2882320
-/

namespace OMA.S_mse_2882320

theorem main : ∀ a : ℕ → ℚ, a 0 = 1 → (∀ n, a (n + 1) = 10 * a n - 3) → ∀ n, a n = (2 * 10 ^ n + 1) / 3 := by
  sorry

end OMA.S_mse_2882320
