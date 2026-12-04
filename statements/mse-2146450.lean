import Mathlib

/-!
# If p > 3 is prime then (p + 1) divides p!

The question asks to show that if `p > 3` is a prime, then `p + 1` divides `p!`.

Source: https://math.stackexchange.com/questions/2146450
-/

namespace OMA.S_mse_2146450

theorem main : ∀ p : ℕ, p.Prime → 3 < p → (p + 1) ∣ Nat.factorial p := by
  sorry

end OMA.S_mse_2146450
