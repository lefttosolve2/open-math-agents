import Mathlib

/-!
# The additive identity of Z_7

The question asks about the additive identity in `ℤ₇`.
Formalized here: in `ZMod 7`, `0` is the additive identity: `x + 0 = x` and `0 + x = x` for every `x`.

Source: https://math.stackexchange.com/questions/868741
-/

namespace OMA.S_mse_868741

theorem main : ∀ x : ZMod 7, x + 0 = x ∧ 0 + x = x := by
  sorry

end OMA.S_mse_868741
