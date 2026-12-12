import Mathlib

/-!
# 364 divides n^91 − n^7

The question asks to prove `n^91 ≡ n^7 (mod 364)`, i.e. `364 ∣ n^91 − n^7`.
Formalized here for every integer `n`.

Source: https://math.stackexchange.com/questions/3430576
-/

namespace OMA.S_mse_3430576

theorem main : ∀ n : ℤ, (364 : ℤ) ∣ n ^ 91 - n ^ 7 := by
  sorry

end OMA.S_mse_3430576
