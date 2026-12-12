import Mathlib

/-!
# If x = y then {x} = {y}

The question asks how to use extensionality to prove `{x} = {y}` from `x = y`.
Formalized here: for `x y : α`, `x = y` implies `({x} : Set α) = {y}`.

Source: https://math.stackexchange.com/questions/4847106
-/

namespace OMA.S_mse_4847106

theorem main : ∀ (α : Type) (x y : α), x = y → ({x} : Set α) = {y} := by
  sorry

end OMA.S_mse_4847106
