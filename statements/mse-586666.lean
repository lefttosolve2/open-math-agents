import Mathlib

/-!
# No integer a makes a^2 - 3a - 19 divisible by 289

The question asks to prove that there is no integer `a` for which `a^2 - 3a - 19` is divisible by `289`.

Source: https://math.stackexchange.com/questions/586666
-/

namespace OMA.S_mse_586666

theorem main : ¬ ∃ a : ℤ, (289 : ℤ) ∣ a ^ 2 - 3 * a - 19 := by
  sorry

end OMA.S_mse_586666
