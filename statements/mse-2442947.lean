import Mathlib

/-!
# If a divides c and every s·b + t·c, then a divides b

The question asks whether `a ∣ c` and `∀ s t, a ∣ s·b + t·c` imply `a ∣ b`.
Formalized here: for integers `a, b, c`, that implication.

Source: https://math.stackexchange.com/questions/2442947
-/

namespace OMA.S_mse_2442947

theorem main : ∀ a b c : ℤ, a ∣ c → (∀ s t : ℤ, a ∣ s * b + t * c) → a ∣ b := by
  sorry

end OMA.S_mse_2442947
