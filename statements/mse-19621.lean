import Mathlib

/-!
# In a field {0, 1, a, b} with four elements, a² = b

The question: let `F = {0, 1, a, b}` be a field with four elements. Prove that `a² = b`. Formalized for any field `F` whose elements are exactly `0, 1, a, b` with these four distinct.

Source: https://math.stackexchange.com/questions/19621
-/

namespace OMA.S_mse_19621

theorem main : ∀ (F : Type*) [Field F] (a b : F), (∀ x : F, x = 0 ∨ x = 1 ∨ x = a ∨ x = b) → a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → a ≠ b → a ^ 2 = b := by
  sorry

end OMA.S_mse_19621
