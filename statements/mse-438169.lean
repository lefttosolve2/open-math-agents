import Mathlib

/-!
# 100!/(50! 2^50) is an integer

The question asks to prove that `100! / (50! · 2^50)` is an integer, i.e. `50! · 2^50` divides `100!`.

Source: https://math.stackexchange.com/questions/438169
-/

namespace OMA.S_mse_438169

theorem main : Nat.factorial 50 * 2 ^ 50 ∣ Nat.factorial 100 := by
  sorry

end OMA.S_mse_438169
