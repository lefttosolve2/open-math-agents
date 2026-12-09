import Mathlib

/-!
# u₀ = 6, uₙ₊₁ = uₙ/2 + 1/uₙ converges to √2

The question: with `u₀ = 6` and `uₙ₊₁ = uₙ/2 + 1/uₙ`, find `lim uₙ`. The limit is `√2` (the calculator value 12.164 in the question is not the limit). By induction `√2 ≤ uₙ` (AM-GM) and `uₙ₊₁ − √2 ≤ (uₙ − √2)/2` (since `1/uₙ ≤ √2/2`), so `0 ≤ uₙ − √2 ≤ (6 − √2)/2ⁿ`.

Source: https://math.stackexchange.com/questions/409719
-/

namespace OMA.S_mse_409719

theorem main : ∀ u : ℕ → ℝ, u 0 = 6 → (∀ n, u (n + 1) = u n / 2 + 1 / u n) → Filter.Tendsto u Filter.atTop (nhds (Real.sqrt 2)) := by
  sorry

end OMA.S_mse_409719
