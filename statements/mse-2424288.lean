import Mathlib

/-!
# If aₙ > c > 0 and ∑ 1/aₙ converges, then ∑ 1/(aₙ − c) converges

The question: if `aₙ > c > 0` for all `n` and `∑ 1/aₙ` converges, prove `∑ 1/(aₙ − c)` converges. Both series have positive terms, so convergence is `Summable`. Since `1/aₙ → 0`, eventually `aₙ > 2c`, so `aₙ − c > aₙ/2` and `1/(aₙ − c) < 2/aₙ`.

Source: https://math.stackexchange.com/questions/2424288
-/

namespace OMA.S_mse_2424288

theorem main : ∀ (a : ℕ → ℝ) (c : ℝ), 0 < c → (∀ n, c < a n) → Summable (fun n => 1 / a n) → Summable (fun n => 1 / (a n - c)) := by
  sorry

end OMA.S_mse_2424288
