import Mathlib

/-!
# If f(0) = 1 and f′ ≥ f on (0, ∞), then f′(x) ≥ eˣ for x > 0

The question: `f : [0, ∞) → ℝ` is differentiable with `f(0) = 1` and `f′(x) ≥ f(x)` for all `x > 0`; show `f′(x) ≥ eˣ` for all `x > 0`. Stated with `f` continuous on `[0, ∞)` and with derivative `f′` at every `x > 0` (implied by the hypothesis). `g(x) = e^{−x} f(x)` has `g′ = e^{−x}(f′ − f) ≥ 0`, so `g(x) ≥ g(0) = 1`, i.e. `f(x) ≥ eˣ`, and `f′(x) ≥ f(x)`.

Source: https://math.stackexchange.com/questions/1539428
-/

namespace OMA.S_mse_1539428

theorem main : ∀ f f' : ℝ → ℝ, ContinuousOn f (Set.Ici 0) → (∀ x, 0 < x → HasDerivAt f (f' x) x) → f 0 = 1 → (∀ x, 0 < x → f x ≤ f' x) → ∀ x, 0 < x → Real.exp x ≤ f' x := by
  sorry

end OMA.S_mse_1539428
