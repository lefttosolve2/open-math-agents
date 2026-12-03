import Mathlib

/-!
# (x+y+z)^5 - x^5 - y^5 - z^5 = 5(x+y)(y+z)(z+x)k

The question asks for a proof that there is an integer `k` with `(x+y+z)⁵ − x⁵ − y⁵ − z⁵ = 5(x+y)(y+z)(z+x)k`.
Formalized here: for integers `x y z` there is an integer `k` with that identity.

Source: https://math.stackexchange.com/questions/1442793
-/

namespace OMA.S_mse_1442793

theorem main : ∀ x y z : ℤ, ∃ k : ℤ, (x + y + z) ^ 5 - x ^ 5 - y ^ 5 - z ^ 5 = 5 * (x + y) * (y + z) * (z + x) * k := by
  sorry

end OMA.S_mse_1442793
