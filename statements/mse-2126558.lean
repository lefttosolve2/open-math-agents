import Mathlib

/-!
# When ax + by = c has an integer solution

The question asks for a proof that for nonzero integers `a, b, c` there exist integers `x, y` with
`ax + by = c` exactly when `gcd(a, b)` divides `c`.
Formalized here: that equivalence.

Source: https://math.stackexchange.com/questions/2126558
-/

namespace OMA.S_mse_2126558

theorem main : ∀ a b c : ℤ, (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  sorry

end OMA.S_mse_2126558
