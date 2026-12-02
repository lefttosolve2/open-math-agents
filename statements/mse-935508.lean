import Mathlib

/-!
# Coprimality of 4m^2+1 and 4m^2+4m+5

The question asks whether 4m^2 + 1 and 4m^2 + 4m + 5 are coprime for every m ≥ 1. The answer is no: at m = 4 both numbers are divisible by 5.
Formalized here: it is not the case that gcd(4m^2 + 1, 4m^2 + 4m + 5) = 1 for every natural m ≥ 1.

Source: https://math.stackexchange.com/questions/935508
-/

namespace OMA.S_mse_935508

theorem main : ¬ ∀ m : ℕ, 1 ≤ m → Nat.gcd (4 * m ^ 2 + 1) (4 * m ^ 2 + 4 * m + 5) = 1 := by
  sorry

end OMA.S_mse_935508
