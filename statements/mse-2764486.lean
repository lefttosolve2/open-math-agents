import Mathlib

/-!
# max(∫f, ∫g) ≤ ∫ max(f, g)

The question: prove that on `[a, b]`, if `f` and `g` are integrable, then `max(f, g)` is integrable and `max(∫_a^b f, ∫_a^b g) ≤ ∫_a^b max(f, g)`. Integrability is taken in the Lebesgue sense over the interval. Since `f ≤ max(f, g)` and `g ≤ max(f, g)` pointwise, both integrals are bounded by the integral of the maximum.

Source: https://math.stackexchange.com/questions/2764486
-/

namespace OMA.S_mse_2764486

theorem main : ∀ (f g : ℝ → ℝ) (a b : ℝ), a ≤ b → IntervalIntegrable f MeasureTheory.volume a b → IntervalIntegrable g MeasureTheory.volume a b → IntervalIntegrable (fun x => max (f x) (g x)) MeasureTheory.volume a b ∧ max (∫ x in a..b, f x) (∫ x in a..b, g x) ≤ ∫ x in a..b, max (f x) (g x) := by
  sorry

end OMA.S_mse_2764486
