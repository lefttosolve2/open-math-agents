import Mathlib

/-!
# a_0 = 0, a_1 = 1, a_(n+2) = 6a_(n+1) - 9a_n gives a_n = n 3^(n-1)

The question asks: let `a_0 = 0`, `a_1 = 1` and `a_{n+2} = 6a_{n+1} - 9a_n` for `n ≥ 0`; prove `a_n = n 3^{n-1}` for `n ≥ 0`.
Formalized here for an integer sequence `a : ℕ → ℤ`; at `n = 0` both sides are `0`.

Source: https://math.stackexchange.com/questions/2134345
-/

namespace OMA.S_mse_2134345

theorem main : ∀ a : ℕ → ℤ, a 0 = 0 → a 1 = 1 → (∀ n, a (n + 2) = 6 * a (n + 1) - 9 * a n) → ∀ n, a n = n * 3 ^ (n - 1) := by
  sorry

end OMA.S_mse_2134345
