import Mathlib

/-!
# If x + 1/x is an integer, then so is xⁿ + 1/xⁿ for all n ≥ 1

The question: `x` is a nonzero real and `x + 1/x` is an integer; prove that `xⁿ + 1/xⁿ` is an integer for all `n ≥ 1`. Strong induction with `s_{n+1} = s_n·s_1 − s_{n−1}`, where `s_n = xⁿ + 1/xⁿ` and `s_0 = 2`.

Source: https://math.stackexchange.com/questions/4324624
-/

namespace OMA.S_mse_4324624

theorem main : ∀ x : ℝ, x ≠ 0 → (∃ m : ℤ, x + 1 / x = m) → ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, x ^ n + 1 / x ^ n = k := by
  sorry

end OMA.S_mse_4324624
