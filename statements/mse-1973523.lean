import Mathlib

/-!
# a₀ = 1, a₁ = −3, aₙ = −2aₙ₋₁ + 3aₙ₋₂ gives aₙ = (−3)ⁿ

The question: with `a₀ = 1`, `a₁ = −3` and `aₙ = −2aₙ₋₁ + 3aₙ₋₂` for `n ≥ 2`, prove `aₙ = (−3)ⁿ`. Strong induction, run as induction on the pair `(aₙ, aₙ₊₁)`: `−2(−3)^{n+1} + 3(−3)^n = 9(−3)^n = (−3)^{n+2}`.

Source: https://math.stackexchange.com/questions/1973523
-/

namespace OMA.S_mse_1973523

theorem main : ∀ a : ℕ → ℤ, a 0 = 1 → a 1 = -3 → (∀ n, a (n + 2) = -2 * a (n + 1) + 3 * a n) → ∀ n, a n = (-3) ^ n := by
  sorry

end OMA.S_mse_1973523
