import Mathlib

/-!
# The fraction (3n+2)/(4n+3) is reduced

The question asks for a proof that for any integer `n`, the fraction `(3n+2)/(4n+3)` is in lowest terms.
Formalized here: for every integer `n`, `gcd(3n+2, 4n+3) = 1`.

Source: https://math.stackexchange.com/questions/431186
-/

namespace OMA.S_mse_431186

theorem main : ∀ n : ℤ, Int.gcd (3 * n + 2) (4 * n + 3) = 1 := by
  sorry

end OMA.S_mse_431186
