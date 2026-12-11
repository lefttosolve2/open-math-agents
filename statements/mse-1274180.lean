import Mathlib

/-!
# x, x + 6, x + 12, x + 18, x + 24 all prime forces x = 5

The question asks to prove that the integers `x, x + 6, x + 12, x + 18, x + 24` can only all be prime if `x = 5`. Formalized for natural numbers `x`.

Source: https://math.stackexchange.com/questions/1274180
-/

namespace OMA.S_mse_1274180

theorem main : ∀ x : ℕ, x.Prime → (x + 6).Prime → (x + 12).Prime → (x + 18).Prime → (x + 24).Prime → x = 5 := by
  sorry

end OMA.S_mse_1274180
