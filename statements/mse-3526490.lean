import Mathlib

/-!
# 72!/(36!)^2 - 1 is divisible by 73

The question asks to prove that `72!/(36!)² - 1` is divisible by `73`.
Formalized here: `73 ∣ 72 ! / (36 !) ^ 2 - 1`.

Source: https://math.stackexchange.com/questions/3526490
-/

namespace OMA.S_mse_3526490

theorem main : (73 : ℕ) ∣ Nat.factorial 72 / (Nat.factorial 36) ^ 2 - 1 := by
  sorry

end OMA.S_mse_3526490
