import Mathlib

/-!
# 168 divides a^7 - a for odd a

The question asks to prove that `a^7 - a` is divisible by `168` when `a` is odd. Formalized for odd integers `a`; the proof checks `8`, `3`, `7` separately, writing `a = 2k + 1` for the factor `8`.

Source: https://math.stackexchange.com/questions/754360
-/

namespace OMA.S_mse_754360

theorem main : ∀ a : ℤ, Odd a → (168 : ℤ) ∣ a ^ 7 - a := by
  sorry

end OMA.S_mse_754360
