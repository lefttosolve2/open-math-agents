import Mathlib

/-!
# √(6 + √(6 + √(6 + ⋯))) is the real number 3

The question: the usual trick sets `x = √(6 + √(6 + ⋯))` and solves `x² = 6 + x` to get `3`; but is this expression a real number at all? Stated with the infinite radical read as the limit of its finite truncations `a₀ = √6`, `aₙ₊₁ = √(6 + aₙ)`: the sequence converges to `3`. Since `(√(6 + x) − 3)(√(6 + x) + 3) = x − 3`, each step divides the distance to `3` by at least `3`, so `|aₙ − 3| ≤ 3·3⁻ⁿ`.

Source: https://math.stackexchange.com/questions/2998175
-/

namespace OMA.S_mse_2998175

theorem main : ∀ a : ℕ → ℝ, a 0 = Real.sqrt 6 → (∀ n, a (n + 1) = Real.sqrt (6 + a n)) → Filter.Tendsto a Filter.atTop (nhds 3) := by
  sorry

end OMA.S_mse_2998175
