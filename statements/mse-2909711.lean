import Mathlib

/-!
# u_n = n 2^n when u_1 = 2 and u_(n+1) = 2(u_n + u_n/n)

The question asks to prove by induction that `u_n = n × 2^n`, given `u_1 = 2` and `u_{n+1} = 2(u_n + u_n/n)` for `n ≥ 1`.
Formalized here for any rational sequence `u` with those two properties, for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2909711
-/

namespace OMA.S_mse_2909711

theorem main : ∀ u : ℕ → ℚ, u 1 = 2 → (∀ n, 1 ≤ n → u (n + 1) = 2 * (u n + u n / n)) → ∀ n, 1 ≤ n → u n = n * 2 ^ n := by
  sorry

end OMA.S_mse_2909711
