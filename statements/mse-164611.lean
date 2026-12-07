import Mathlib

/-!
# 2ⁿ divides (2n)!

The question: prove that `(2n)!/2ⁿ` is an integer, i.e. `2ⁿ ∣ (2n)!`. Induction: `(2n + 2)! = (2n + 2)(2n + 1)(2n)!` and `2n + 2 = 2(n + 1)`.

Source: https://math.stackexchange.com/questions/164611
-/

namespace OMA.S_mse_164611

theorem main : ∀ n : ℕ, 2 ^ n ∣ Nat.factorial (2 * n) := by
  sorry

end OMA.S_mse_164611
