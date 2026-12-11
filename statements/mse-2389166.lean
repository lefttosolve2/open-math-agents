import Mathlib

/-!
# fₙ = (fₙ₋₁ + fₙ₋₂)/2 converges, to (f₀ + 2f₁)/3

The question: if `(fₙ)` is a sequence of positive numbers with `fₙ = (fₙ₋₁ + fₙ₋₂)/2` for `n > 2`, show `(fₙ)` converges. Indexed from `0` here, so the recurrence is `fₙ₊₂ = (fₙ₊₁ + fₙ)/2`; positivity is not needed and is dropped. The limit is stated: `fₙ = (f₀ + 2f₁)/3 + (2(f₀ − f₁)/3)(−1/2)ⁿ`, which tends to `(f₀ + 2f₁)/3`.

Source: https://math.stackexchange.com/questions/2389166
-/

namespace OMA.S_mse_2389166

theorem main : ∀ f : ℕ → ℝ, (∀ n, f (n + 2) = (f (n + 1) + f n) / 2) → Filter.Tendsto f Filter.atTop (nhds ((f 0 + 2 * f 1) / 3)) := by
  sorry

end OMA.S_mse_2389166
