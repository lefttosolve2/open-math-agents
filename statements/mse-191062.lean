import Mathlib

/-!
# In a field, ab = 0 implies a = 0 or b = 0

The question asks for the general form of a proof that `ab = 0 ⟹ a = 0 ∨ b = 0` in a field.
Formalized here: for elements `a b` of a field `F`, `a * b = 0 → a = 0 ∨ b = 0`.

Source: https://math.stackexchange.com/questions/191062
-/

namespace OMA.S_mse_191062

theorem main : ∀ (F : Type) [Field F] (a b : F), a * b = 0 → a = 0 ∨ b = 0 := by
  sorry

end OMA.S_mse_191062
