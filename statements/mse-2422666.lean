import Mathlib

/-!
# s_0 = 0, s_1 = 4, s_k = 6s_{k-1} - 5s_{k-2} gives s_n = 5^n - 1

The question asks to prove by strong induction that `s_n = 5ⁿ - 1` for all `n ≥ 0`, where `s_0 = 0`, `s_1 = 4`, `s_k = 6s_{k-1} - 5s_{k-2}` for `k ≥ 2`.
Formalized here for an integer sequence.

Source: https://math.stackexchange.com/questions/2422666
-/

namespace OMA.S_mse_2422666

theorem main : ∀ s : ℕ → ℤ, s 0 = 0 → s 1 = 4 → (∀ k : ℕ, 2 ≤ k → s k = 6 * s (k - 1) - 5 * s (k - 2)) → ∀ n : ℕ, s n = 5 ^ n - 1 := by
  sorry

end OMA.S_mse_2422666
