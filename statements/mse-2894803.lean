import Mathlib

/-!
# If a² ∣ b and b³ ∣ c then a⁴b⁵ ∣ c³

The question asks: let `a`, `b` and `c` be integers; prove that if `a² ∣ b` and `b³ ∣ c`, then `a⁴b⁵ ∣ c³`.

Source: https://math.stackexchange.com/questions/2894803
-/

namespace OMA.S_mse_2894803

theorem main : ∀ a b c : ℤ, a ^ 2 ∣ b → b ^ 3 ∣ c → a ^ 4 * b ^ 5 ∣ c ^ 3 := by
  sorry

end OMA.S_mse_2894803
