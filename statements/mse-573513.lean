import Mathlib

/-!
# If a is coprime to n then a is a unit in Z/n

The question asks for a proof that if `a` is coprime to `n` then `a` is a unit in `ℤ/(n)`.
Formalized here: for natural `a` coprime to `n`, `(a : ZMod n)` is a unit.

Source: https://math.stackexchange.com/questions/573513
-/

namespace OMA.S_mse_573513

theorem main : ∀ n a : ℕ, Nat.Coprime a n → IsUnit (a : ZMod n) := by
  sorry

end OMA.S_mse_573513
