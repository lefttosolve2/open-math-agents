import Mathlib

/-!
# If ∑ bₙ diverges with bₙ > 0, then ∑ bₙ/(1 + bₙ) diverges

The question: suppose `∑ bₙ` diverges and `bₙ > 0`; show that `∑ bₙ/(1 + bₙ)` also diverges. Stated with divergence as "not summable". If `∑ bₙ/(1 + bₙ)` converged, its terms would tend to `0`, so eventually `bₙ/(1 + bₙ) < 1/2`, which gives `bₙ < 1` and then `bₙ ≤ 2bₙ/(1 + bₙ)`; by comparison `∑ bₙ` would converge.

Source: https://math.stackexchange.com/questions/1212473
-/

namespace OMA.S_mse_1212473

theorem main : ∀ b : ℕ → ℝ, (∀ n, 0 < b n) → ¬ Summable b → ¬ Summable (fun n => b n / (1 + b n)) := by
  sorry

end OMA.S_mse_1212473
