import Mathlib

/-!
# ax + by = c has no integer solution if gcd(a, b) ∤ c

The question asks to prove that the Diophantine equation `ax + by = c` has no integer solutions if `gcd(a, b)` does not divide `c`.

Source: https://math.stackexchange.com/questions/895939
-/

namespace OMA.S_mse_895939

theorem main : ∀ a b c : ℤ, ¬ ((Int.gcd a b : ℕ) : ℤ) ∣ c → ¬ ∃ x y : ℤ, a * x + b * y = c := by
  sorry

end OMA.S_mse_895939
