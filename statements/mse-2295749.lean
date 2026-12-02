import Mathlib

/-!
# Explicit formula for a_{n+1} = (1 + 1/n)^n a_n with a_1 = 1

The question asks to find and prove by induction an explicit formula for `a_n` with `a_1 = 1` and `a_{n+1} = (1 + 1/n)ⁿ a_n`.
Formalized here: `a_{m+1} = (m + 1)^m / m!` for every `m` (that is, `a_n = n^(n-1)/(n-1)!`).

Source: https://math.stackexchange.com/questions/2295749
-/

namespace OMA.S_mse_2295749

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → (∀ n, 1 ≤ n → a (n + 1) = (1 + 1 / (n : ℝ)) ^ n * a n) → ∀ m : ℕ, a (m + 1) = ((m : ℝ) + 1) ^ m / (m.factorial : ℝ) := by
  sorry

end OMA.S_mse_2295749
