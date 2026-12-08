import Mathlib

/-!
# Two divergent positive series whose termwise minimum converges

The question: find series `Σ aₙ` and `Σ bₙ`, both divergent, for which `Σ min(aₙ, bₙ)` converges. Stated: there are positive sequences `a`, `b` with `Σ aₙ` and `Σ bₙ` divergent (not summable) and `Σ min(aₙ, bₙ)` convergent. Take `aₙ = 1` for even `n` and `1/(n + 1)²` for odd `n`, and `bₙ` the other way round; then `min(aₙ, bₙ) = 1/(n + 1)²`, while `aₙ` and `bₙ` do not tend to `0`.

Source: https://math.stackexchange.com/questions/12986
-/

namespace OMA.S_mse_12986

theorem main : ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧ (∀ n, 0 < b n) ∧ ¬ Summable a ∧ ¬ Summable b ∧ Summable (fun n => min (a n) (b n)) := by
  sorry

end OMA.S_mse_12986
