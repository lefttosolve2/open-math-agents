import Mathlib

/-!
# Z/5 is a field and Z/6 is not

The question asks for which `m ∈ {5, 6}` the ring `ℤ/mℤ` is a field.
Formalized here: `ZMod 5` is a field and `ZMod 6` is not.

Source: https://math.stackexchange.com/questions/455032
-/

namespace OMA.S_mse_455032

theorem main : IsField (ZMod 5) ∧ ¬ IsField (ZMod 6) := by
  sorry

end OMA.S_mse_455032
