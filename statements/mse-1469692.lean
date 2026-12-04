import Mathlib

/-!
# If ar + bs = gcd(a, b) then r and s are relatively prime

The question asks: let `a, b` be positive integers with `d = gcd(a, b)`, and let `r, s` be integers with `ar + bs = d`; show that `r` and `s` are relatively prime.

Source: https://math.stackexchange.com/questions/1469692
-/

namespace OMA.S_mse_1469692

theorem main : ∀ a b r s : ℤ, 0 < a → 0 < b → a * r + b * s = Int.gcd a b → IsCoprime r s := by
  sorry

end OMA.S_mse_1469692
