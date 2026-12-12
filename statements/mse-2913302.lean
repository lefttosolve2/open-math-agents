import Mathlib

/-!
# u₁ = 1, u_{n+1} = 1 + 1/u_n converges to (1 + √5)/2

The question: prove that the sequence with `u₁ = 1` and `u_{n+1} = 1 + 1/u_n` is convergent. Indexed from `0`; the statement also names the limit `φ = (1 + √5)/2`. Since `u_n ≥ 1` and `φ = 1 + 1/φ`, `|u_{n+1} − φ| = |u_n − φ|/(u_n φ) ≤ (2/3)|u_n − φ|`.

Source: https://math.stackexchange.com/questions/2913302
-/

namespace OMA.S_mse_2913302

theorem main : ∀ u : ℕ → ℝ, u 0 = 1 → (∀ n, u (n + 1) = 1 + 1 / u n) → Filter.Tendsto u Filter.atTop (nhds ((1 + Real.sqrt 5) / 2)) := by
  sorry

end OMA.S_mse_2913302
