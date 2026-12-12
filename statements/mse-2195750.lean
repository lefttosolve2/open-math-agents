import Mathlib

/-!
# Two divergent series can have a convergent sum and a convergent difference

The question: prove or disprove that if `∑ aₙ` and `∑ bₙ` both diverge, then `∑ (aₙ ± bₙ)` necessarily diverges. It is false for both signs. Formalized as the negation of both claims. For `+` take `aₙ = 1`, `bₙ = −1`; for `−` take `aₙ = bₙ = 1`; in each case the combined series is the zero series.

Source: https://math.stackexchange.com/questions/2195750
-/

namespace OMA.S_mse_2195750

theorem main : ¬ (∀ a b : ℕ → ℝ, ¬ Summable a → ¬ Summable b → ¬ Summable (fun n => a n + b n)) ∧ ¬ (∀ a b : ℕ → ℝ, ¬ Summable a → ¬ Summable b → ¬ Summable (fun n => a n - b n)) := by
  sorry

end OMA.S_mse_2195750
