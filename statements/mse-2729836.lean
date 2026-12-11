import Mathlib

/-!
# a₁ = 1/2, aₙ₊₁ = 1/(2 + aₙ) converges (to √2 − 1)

The question: show the sequence `a₁ = 1/2`, `aₙ₊₁ = 1/(2 + aₙ)` converges; the asker knows the limit would be `√2 − 1`. Indexed from `0`; the statement gives convergence to `√2 − 1`. With `L = √2 − 1`, `L(2 + L) = 1` and `aₙ₊₁ − L = −L(aₙ − L)/(2 + aₙ)`; since `aₙ ≥ 0` and `L ≤ 1/2`, `|aₙ₊₁ − L| ≤ |aₙ − L|/4`.

Source: https://math.stackexchange.com/questions/2729836
-/

namespace OMA.S_mse_2729836

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 / 2 → (∀ n, a (n + 1) = 1 / (2 + a n)) → Filter.Tendsto a Filter.atTop (nhds (Real.sqrt 2 - 1)) := by
  sorry

end OMA.S_mse_2729836
