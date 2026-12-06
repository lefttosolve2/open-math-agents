import Mathlib

/-!
# (∑ aₖbₖ)² ≤ (∑ bₖaₖ²)(∑ bₖ) for bₖ ≥ 0

The question: prove `(∑_k a_k b_k)² ≤ ∑_k b_k a_k² · ∑_k b_k` using Cauchy–Schwarz. Stated for vectors indexed by `Fin n` with all `b_k ≥ 0` (needed for the inequality). Apply Cauchy–Schwarz to `a_k √b_k` and `√b_k`.

Source: https://math.stackexchange.com/questions/1474912
-/

namespace OMA.S_mse_1474912

theorem main : ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ k, 0 ≤ b k) → (∑ k, a k * b k) ^ 2 ≤ (∑ k, b k * a k ^ 2) * ∑ k, b k := by
  sorry

end OMA.S_mse_1474912
