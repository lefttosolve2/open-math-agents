import Mathlib

/-!
# xₙ, yₙ > 0, (yₙ) bounded and xₙ/yₙ → 0 ⟹ xₙ → 0

The question: if `(xₙ)` and `(yₙ)` are positive real sequences such that `(yₙ)` is bounded and `lim xₙ/yₙ = 0`, prove that `lim xₙ = 0`. The proof squeezes `0 < xₙ ≤ M · (xₙ/yₙ)`.

Source: https://math.stackexchange.com/questions/12434
-/

namespace OMA.S_mse_12434

theorem main : ∀ x y : ℕ → ℝ, (∀ n, 0 < x n) → (∀ n, 0 < y n) → (∃ M, ∀ n, y n ≤ M) → Filter.Tendsto (fun n => x n / y n) Filter.atTop (nhds 0) → Filter.Tendsto x Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_12434
