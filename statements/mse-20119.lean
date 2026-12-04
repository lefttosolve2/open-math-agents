import Mathlib

/-!
# x + y = s with gcd(x, y) = g is solvable iff g divides s

The question asks: for integers `s` and `g > 0`, prove that integers `x, y` with `x + y = s` and `gcd(x, y) = g` exist if and only if `g ∣ s`.
Formalized here over `ℤ` with `Int.gcd` (a natural number, cast to `ℤ`).

Source: https://math.stackexchange.com/questions/20119
-/

namespace OMA.S_mse_20119

theorem main : ∀ s g : ℤ, 0 < g → ((∃ x y : ℤ, x + y = s ∧ (Int.gcd x y : ℤ) = g) ↔ g ∣ s) := by
  sorry

end OMA.S_mse_20119
