import Mathlib

/-!
# If aₙ → A ≠ 0 and (aₙbₙ) converges, then (bₙ) converges

The question: `(aₙ)` converges to `A ≠ 0` and `(aₙbₙ)` converges; prove that `(bₙ)` converges. Real sequences indexed from `0`; the limit of `aₙbₙ` is named `C`. Eventually `aₙ ≠ 0`, and there `bₙ = aₙbₙ/aₙ → C/A`.

Source: https://math.stackexchange.com/questions/308158
-/

namespace OMA.S_mse_308158

theorem main : ∀ (a b : ℕ → ℝ) (A C : ℝ), A ≠ 0 → Filter.Tendsto a Filter.atTop (nhds A) → Filter.Tendsto (fun n => a n * b n) Filter.atTop (nhds C) → ∃ B : ℝ, Filter.Tendsto b Filter.atTop (nhds B) := by
  sorry

end OMA.S_mse_308158
