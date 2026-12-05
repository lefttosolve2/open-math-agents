import Mathlib

/-!
# x^(1/n) > x^(1/(n+1)) for x > 1

The question: prove that for any `x > 1`, `x^(1/n) > x^(1/(n+1))`. Formalized for natural `n ≥ 1` with real exponents. Since `x > 1`, `t ↦ x^t` is strictly increasing, and `1/(n+1) < 1/n`.

Source: https://math.stackexchange.com/questions/484389
-/

namespace OMA.S_mse_484389

theorem main : ∀ (x : ℝ) (n : ℕ), 1 < x → 0 < n → x ^ ((1 : ℝ) / n) > x ^ ((1 : ℝ) / (n + 1)) := by
  sorry

end OMA.S_mse_484389
