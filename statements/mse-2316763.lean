import Mathlib

/-!
# If aₙ > 0 and ∑ aₙ diverges, then ∑ aₙ/(1 + aₙ) diverges

The question: let `aₙ > 0` for all `n`; if `∑ aₙ` diverges, prove `∑ aₙ/(1 + aₙ)` diverges. For series of positive terms, divergence is stated as not `Summable`. If `bₙ = aₙ/(1 + aₙ)` were summable, then `bₙ → 0`, so eventually `bₙ < 1/2`, hence `aₙ < 1` and `aₙ ≤ 2bₙ`, making `∑ aₙ` converge.

Source: https://math.stackexchange.com/questions/2316763
-/

namespace OMA.S_mse_2316763

theorem main : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → ¬ Summable a → ¬ Summable (fun n => a n / (1 + a n)) := by
  sorry

end OMA.S_mse_2316763
