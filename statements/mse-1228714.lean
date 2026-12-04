import Mathlib

/-!
# u_1 = 2, u_(k+1) = 2u_k + 1 gives u_n = 3*2^(n-1) - 1

The question asks: the sequence `u_1, u_2, …` is defined by `u_1 = 2` and `u_{k+1} = 2u_k + 1`; prove by induction that `u_n = 3 × 2^{n-1} - 1` for all `n ≥ 1`.
Formalized here for a sequence `u : ℕ → ℕ` (the index `0` is unused).

Source: https://math.stackexchange.com/questions/1228714
-/

namespace OMA.S_mse_1228714

theorem main : ∀ u : ℕ → ℕ, u 1 = 2 → (∀ k, 1 ≤ k → u (k + 1) = 2 * u k + 1) → ∀ n, 1 ≤ n → u n = 3 * 2 ^ (n - 1) - 1 := by
  sorry

end OMA.S_mse_1228714
