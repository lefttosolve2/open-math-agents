import Mathlib

/-!
# ad − bc = 1, w = au + bv, z = cu + dv ⟹ gcd(u, v) = gcd(w, z)

The question: `ad − bc = 1`, `w = au + bv` and `z = cu + dv`. Prove `gcd(u, v) = gcd(w, z)`.

Source: https://math.stackexchange.com/questions/1658971
-/

namespace OMA.S_mse_1658971

theorem main : ∀ a b c d u v w z : ℤ, a * d - b * c = 1 → w = a * u + b * v → z = c * u + d * v → Int.gcd u v = Int.gcd w z := by
  sorry

end OMA.S_mse_1658971
