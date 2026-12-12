import Mathlib

/-!
# In a field with 4 elements, every x ≠ 0, 1 satisfies x² = x + 1

The question: for a field `F` of order `4`, prove that every element other than `0` and `1` satisfies `x² = x + 1`. The multiplicative group has order `3`, so `x³ = 1`, and `x ≠ 1` gives `x² + x + 1 = 0`. Also `4 = 0` in `F`, so `2 = 0`, and `x² = −x − 1 = x + 1`.

Source: https://math.stackexchange.com/questions/2783490
-/

namespace OMA.S_mse_2783490

theorem main : ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 4 → ∀ x : F, x ≠ 0 → x ≠ 1 → x ^ 2 = x + 1 := by
  sorry

end OMA.S_mse_2783490
