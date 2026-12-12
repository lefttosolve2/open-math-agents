import Mathlib

/-!
# Some f : ℝ → ℝ has f(f(x)) = −x, and no continuous one does

The question: find `f : ℝ → ℝ` with `f(f(x)) = −x` for all real `x`, and ask whether such an `f` can be continuous. Both parts are stated: such an `f` exists, and no continuous `f` has the property. The witness sends `x > 0` to `x + 1` when `⌈x⌉` is odd and to `1 − x` when `⌈x⌉` is even, fixes `0`, and is odd. A continuous `f` with the property is injective, hence strictly monotone, so `f ∘ f` is strictly increasing, while `x ↦ −x` is not.

Source: https://math.stackexchange.com/questions/312385
-/

namespace OMA.S_mse_312385

theorem main : (∃ f : ℝ → ℝ, ∀ x, f (f x) = -x) ∧ ¬ ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, f (f x) = -x := by
  sorry

end OMA.S_mse_312385
