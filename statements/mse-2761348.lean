import Mathlib

/-!
# u_n = (3+sqrt 5)^n + (3-sqrt 5)^n satisfies u_{n+1} = 6u_n - 4u_{n-1}

The question asks to show `u_{n+1} = 6u_n - 4u_{n-1}` for `u_n = (3+√5)ⁿ + (3-√5)ⁿ`.
Formalized here for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2761348
-/

namespace OMA.S_mse_2761348

theorem main : ∀ n : ℕ, 1 ≤ n → (3 + Real.sqrt 5) ^ (n + 1) + (3 - Real.sqrt 5) ^ (n + 1) = 6 * ((3 + Real.sqrt 5) ^ n + (3 - Real.sqrt 5) ^ n) - 4 * ((3 + Real.sqrt 5) ^ (n - 1) + (3 - Real.sqrt 5) ^ (n - 1)) := by
  sorry

end OMA.S_mse_2761348
