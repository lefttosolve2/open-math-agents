import Mathlib

/-!
# |v| + |v + w| + |w + z| + |2 + z| ≥ 2 for complex v, w, z

The question asks to show `|v| + |v + w| + |w + z| + |2 + z| ≥ 2` for complex numbers `v, w, z`.
Formalized with the complex modulus written as the norm `‖·‖` on ℂ.

Source: https://math.stackexchange.com/questions/2845117
-/

namespace OMA.S_mse_2845117

theorem main : ∀ v w z : ℂ, ‖v‖ + ‖v + w‖ + ‖w + z‖ + ‖2 + z‖ ≥ 2 := by
  sorry

end OMA.S_mse_2845117
