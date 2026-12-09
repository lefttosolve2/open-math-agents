import Mathlib

/-!
# a₁ = 1, a₂ = 2, aₙ = aₙ₋₂/4 + 3aₙ₋₁/4 is Cauchy with limit 9/5

The question: with `a₁ = 1`, `a₂ = 2` and `aₙ = ¼aₙ₋₂ + ¾aₙ₋₁`, prove that `(aₙ)` is Cauchy and find its limit. Indexed from `0` here (`a 0 = 1`, `a 1 = 2`). By induction `aₙ = 9/5 − (4/5)(−1/4)ⁿ`, so the limit is `9/5`.

Source: https://math.stackexchange.com/questions/4298951
-/

namespace OMA.S_mse_4298951

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 → a 1 = 2 → (∀ n, a (n + 2) = a n / 4 + 3 * a (n + 1) / 4) → CauchySeq a ∧ Filter.Tendsto a Filter.atTop (nhds (9 / 5)) := by
  sorry

end OMA.S_mse_4298951
