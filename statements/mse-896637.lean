import Mathlib

/-!
# ax + by = c has no integer solution when gcd(a, b) does not divide c

If `gcd(a, b)` does not divide `c`, the Diophantine equation `ax + by = c` has no integer solution.

Source: https://math.stackexchange.com/questions/896637
-/

namespace OMA.S_mse_896637

theorem main : ∀ a b c : ℤ, ¬ ((Int.gcd a b : ℕ) : ℤ) ∣ c → ¬ ∃ x y : ℤ, a * x + b * y = c := by
  sorry

end OMA.S_mse_896637
