import Mathlib

/-!
# If a ∣ m and (a + 1) ∣ m then a(a + 1) ∣ m

The question asks to show: if `a ∣ m` and `(a + 1) ∣ m`, then `a(a + 1) ∣ m`.
Formalized here for integers `a`, `m`.

Source: https://math.stackexchange.com/questions/3118
-/

namespace OMA.S_mse_3118

theorem main : ∀ a m : ℤ, a ∣ m → a + 1 ∣ m → a * (a + 1) ∣ m := by
  sorry

end OMA.S_mse_3118
