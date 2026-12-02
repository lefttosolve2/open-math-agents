import Mathlib

/-!
# a_n = 2^n - 1 for a_0 = 0, a_{n+1} = 2 a_n + 1

The question asks for a proof by induction that `a_n = 2^n - 1` for all `n`, given `a_0 = 0` and `a_{n+1} = 2 a_n + 1`.
Formalized here: for an integer sequence `a` with `a 0 = 0` and `a (n+1) = 2 * a n + 1`, `a n = 2 ^ n - 1` for all `n`.

Source: https://math.stackexchange.com/questions/1093366
-/

namespace OMA.S_mse_1093366

theorem main : ∀ a : ℕ → ℤ, a 0 = 0 → (∀ n : ℕ, a (n + 1) = 2 * a n + 1) → ∀ n : ℕ, a n = 2 ^ n - 1 := by
  sorry

end OMA.S_mse_1093366
