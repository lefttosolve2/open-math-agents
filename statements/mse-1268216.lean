import Mathlib

/-!
# If f is additive and f(x) → L as x → 0, then L = 0

The question: `f : ℝ → ℝ` satisfies `f(x + y) = f(x) + f(y)` for all `x, y`; if `lim_{x→0} f(x) = L`, prove `L = 0`. Stated with the punctured limit at `0`. Since `f(2x) = 2f(x)` and `x ↦ 2x` maps the punctured neighbourhood filter of `0` to itself, `f(2x) → L` and `f(2x) = 2f(x) → 2L`; by uniqueness of limits `L = 2L`.

Source: https://math.stackexchange.com/questions/1268216
-/

namespace OMA.S_mse_1268216

theorem main : ∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → ∀ L : ℝ, Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds L) → L = 0 := by
  sorry

end OMA.S_mse_1268216
