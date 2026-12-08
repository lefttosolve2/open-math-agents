import Mathlib

/-!
# If xₙ = (xₙ₋₁ + xₙ₋₂)/2, then xₙ → (x₀ + 2x₁)/3

The question: the sequence `xₙ` satisfies `xₙ = (xₙ₋₁ + xₙ₋₂)/2`; express `lim xₙ` in terms of `x₀` and `x₁` (the options include `(x₀ + 2x₁)/3`). The limit is `(x₀ + 2x₁)/3` for every real `x₀, x₁`. The quantity `xₙ₊₁ + xₙ/2` is constant, so `xₙ − L = (x₀ − L)(−1/2)ⁿ` with `L = (x₀ + 2x₁)/3`.

Source: https://math.stackexchange.com/questions/2276402
-/

namespace OMA.S_mse_2276402

theorem main : ∀ x : ℕ → ℝ, (∀ n, x (n + 2) = (x (n + 1) + x n) / 2) → Filter.Tendsto x Filter.atTop (nhds ((x 0 + 2 * x 1) / 3)) := by
  sorry

end OMA.S_mse_2276402
