import Mathlib

/-!
# If a = bc + 1 then gcd(a, b) = 1

The question asks for a proof that if `a = bc + 1` then `(a, b) = 1`.
Formalized here: for integers `a, b, c` with `a = b * c + 1`, `gcd(a, b) = 1`.

Source: https://math.stackexchange.com/questions/1709075
-/

namespace OMA.S_mse_1709075

theorem main : ∀ a b c : ℤ, a = b * c + 1 → Int.gcd a b = 1 := by
  sorry

end OMA.S_mse_1709075
