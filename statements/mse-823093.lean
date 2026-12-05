import Mathlib

/-!
# a₁ = 1, aₙ = 1 + aₙ₋₁/(1 + aₙ₋₁) is increasing

The question: with `a₁ = 1` and `aₙ = 1 + aₙ₋₁/(1 + aₙ₋₁)`, how to prove the sequence is increasing (its limit, `(1 + √5)/2`, is not formalized here). Stated for a real sequence indexed from `1`. The map `g(t) = 1 + t/(1+t)` is increasing for `t > 0`, and `a₁ = 1 < 3/2 = a₂`, so by induction `aₙ < aₙ₊₁`.

Source: https://math.stackexchange.com/questions/823093
-/

namespace OMA.S_mse_823093

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → (∀ n, 1 ≤ n → a (n + 1) = 1 + a n / (1 + a n)) → ∀ n, 1 ≤ n → a n < a (n + 1) := by
  sorry

end OMA.S_mse_823093
