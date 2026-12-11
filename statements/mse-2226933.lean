import Mathlib

/-!
# a₁ = 4, aₙ₊₁ = 3 − 2/aₙ converges to 2

The question: show that `a₁ = 4`, `aₙ₊₁ = 3 − 2/aₙ` converges to `2`. Indexed by `ℕ`; `a 0` is unconstrained. Since `aₙ₊₁ − 2 = (aₙ − 2)/aₙ`, induction gives `aₙ ≥ 2` and `aₙ − 2 ≤ 2·(1/2)^{n−1}`.

Source: https://math.stackexchange.com/questions/2226933
-/

namespace OMA.S_mse_2226933

theorem main : ∀ a : ℕ → ℝ, a 1 = 4 → (∀ n, 1 ≤ n → a (n + 1) = 3 - 2 / a n) → Filter.Tendsto a Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_2226933
