import Mathlib

/-!
# x + λ/x ≥ 2√λ for x, λ > 0

The question: for `λ > 0` and `x > 0`, show `x + λ/x ≥ 2√λ`. The difference equals `(x − √λ)²/x`.

Source: https://math.stackexchange.com/questions/403750
-/

namespace OMA.S_mse_403750

theorem main : ∀ x l : ℝ, 0 < x → 0 < l → x + l / x ≥ 2 * Real.sqrt l := by
  sorry

end OMA.S_mse_403750
