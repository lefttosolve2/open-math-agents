import Mathlib

/-!
# If g > 0 and f/g → L > 0, then g → 0 iff f → 0

The question: given `g(x) > 0` for all real `x` and `lim_{x→∞} f(x)/g(x) = L > 0`, prove (1) if `g → 0` then `f → 0`, and (2) conclude `g → 0 ⟺ f → 0` as `x → ∞`. Formalized as the equivalence (2), which contains (1). Forward: `f = (f/g)·g → L·0`. Backward: eventually `f ≠ 0`, so `g = f/(f/g) → 0/L`.

Source: https://math.stackexchange.com/questions/1874894
-/

namespace OMA.S_mse_1874894

theorem main : ∀ (f g : ℝ → ℝ) (L : ℝ), (∀ x, 0 < g x) → 0 < L → Filter.Tendsto (fun x => f x / g x) Filter.atTop (nhds L) → (Filter.Tendsto g Filter.atTop (nhds 0) ↔ Filter.Tendsto f Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mse_1874894
