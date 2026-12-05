import Mathlib

/-!
# (3n)!/(2ⁿ · 3ⁿ) is an integer

The question: prove that `(3n)!/(2ⁿ × 3ⁿ)` is an integer. Formalized as `2ⁿ · 3ⁿ ∣ (3n)!`. The proof is induction: `(3n + 3)!/(3n)! = (3n + 1)(3n + 2)(3n + 3)` is divisible by `6`.

Source: https://math.stackexchange.com/questions/243805
-/

namespace OMA.S_mse_243805

theorem main : ∀ n : ℕ, 2 ^ n * 3 ^ n ∣ Nat.factorial (3 * n) := by
  sorry

end OMA.S_mse_243805
