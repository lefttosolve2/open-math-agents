import Mathlib

/-!
# mZ is a subgroup of nZ iff n divides m

The question asks to show that `mℤ` is a subgroup of `nℤ` if and only if `n ∣ m`.
Formalized here: for integers `m n`, `AddSubgroup.zmultiples m ≤ AddSubgroup.zmultiples n ↔ n ∣ m`.

Source: https://math.stackexchange.com/questions/3155650
-/

namespace OMA.S_mse_3155650

theorem main : ∀ m n : ℤ, AddSubgroup.zmultiples m ≤ AddSubgroup.zmultiples n ↔ n ∣ m := by
  sorry

end OMA.S_mse_3155650
