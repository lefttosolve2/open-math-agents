import Mathlib

/-!
# If x_{n+1} = a xₙ + b with 0 < a < 1, then xₙ → b/(1 − a)

The question: `a, b ∈ ℝ`, `0 < a < 1`, and `x_{n+1} = a xₙ + b` for `n ≥ 0`; prove `xₙ → b/(1 − a)` for any starting value `x₀`. With `L = b/(1 − a)` one has `aL + b = L`, so `xₙ = L + aⁿ(x₀ − L)` by induction, and `aⁿ → 0`.

Source: https://math.stackexchange.com/questions/2041571
-/

namespace OMA.S_mse_2041571

theorem main : ∀ (a b : ℝ) (x : ℕ → ℝ), 0 < a → a < 1 → (∀ n, x (n + 1) = a * x n + b) → Filter.Tendsto x Filter.atTop (nhds (b / (1 - a))) := by
  sorry

end OMA.S_mse_2041571
