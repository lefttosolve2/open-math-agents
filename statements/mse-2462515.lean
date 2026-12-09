import Mathlib

/-!
# If f(x) → L as x → a, then f(2x) → L as x → a/2

The question: let `f : ℝ → ℝ`, `a, L ∈ ℝ`, and `lim_{x→a} f(x) = L`; prove `lim_{x→a/2} f(2x) = L`. Both limits are taken over punctured neighbourhoods. The map `x ↦ 2x` sends a punctured neighbourhood of `a/2` into a punctured neighbourhood of `a`.

Source: https://math.stackexchange.com/questions/2462515
-/

namespace OMA.S_mse_2462515

theorem main : ∀ (f : ℝ → ℝ) (a L : ℝ), Filter.Tendsto f (nhdsWithin a {a}ᶜ) (nhds L) → Filter.Tendsto (fun x => f (2 * x)) (nhdsWithin (a / 2) {a / 2}ᶜ) (nhds L) := by
  sorry

end OMA.S_mse_2462515
