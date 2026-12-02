import Mathlib

/-!
# 4 | m - n is an equivalence relation on the integers

The question asks for a proof that the relation `4 ∣ m - n` is an equivalence relation on `ℤ`.
Formalized here: `fun m n : ℤ => (4 : ℤ) ∣ m - n` is an `Equivalence`.

Source: https://math.stackexchange.com/questions/366614
-/

namespace OMA.S_mse_366614

theorem main : Equivalence (fun m n : ℤ => (4 : ℤ) ∣ m - n) := by
  sorry

end OMA.S_mse_366614
