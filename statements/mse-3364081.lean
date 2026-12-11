import Mathlib

/-!
# If |Bₙ − Bₙ₋₁| < 1/n! for all n ≥ 1, then (Bₙ) is Cauchy

The question: prove that `(Bₙ)` is a Cauchy sequence given `|Bₙ − Bₙ₋₁| < 1/n!`. Real sequence indexed from `0`, hypothesis for `n ≥ 1`. Consecutive distances are bounded by `1/(n + 1)!`, which is summable.

Source: https://math.stackexchange.com/questions/3364081
-/

namespace OMA.S_mse_3364081

theorem main : ∀ B : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → |B n - B (n - 1)| < 1 / (Nat.factorial n : ℝ)) → CauchySeq B := by
  sorry

end OMA.S_mse_3364081
