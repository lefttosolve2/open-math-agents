import Mathlib

/-!
# A continuous f ≥ 0 on [0, ∞) with f(x) → ∞ attains its minimum

The question: `f` is real and continuous on `D = [0, ∞)`, `f(x) ≥ 0` on `D`, and `lim_{x→∞} f(x) = ∞`; prove `f` attains its minimum on `D`. `f` is written on `ℝ` with continuity on `[0, ∞)`. Beyond some `M`, `f > f(0)`; on the compact interval `[0, max M 0]`, `f` attains a minimum, which is at most `f(0)` and so is the minimum on `D`.

Source: https://math.stackexchange.com/questions/2524381
-/

namespace OMA.S_mse_2524381

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) → (∀ x, 0 ≤ x → 0 ≤ f x) → Filter.Tendsto f Filter.atTop Filter.atTop → ∃ x₀, 0 ≤ x₀ ∧ ∀ x, 0 ≤ x → f x₀ ≤ f x := by
  sorry

end OMA.S_mse_2524381
