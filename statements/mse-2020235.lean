import Mathlib

/-!
# If {a,b} = {c,d} then (a = c and b = d) or (a = d and b = c)

The question asks how to prove: if `{a, b} = {c, d}` then `(a = c ∧ b = d) ∨ (a = d ∧ b = c)`.
Formalized here: that implication for sets over any type.

Source: https://math.stackexchange.com/questions/2020235
-/

namespace OMA.S_mse_2020235

theorem main : ∀ (α : Type) (a b c d : α), ({a, b} : Set α) = {c, d} → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  sorry

end OMA.S_mse_2020235
