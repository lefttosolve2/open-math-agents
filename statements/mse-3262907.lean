import Mathlib

/-!
# (A - B) intersect (C - B) is not A - (B union C) in general

The question asks whether `(A \ B) ∩ (C \ B) = A \ (B ∪ C)` holds for all sets `A, B, C`.
Formalized here: it does not; the statement fails for some sets of natural numbers.

Source: https://math.stackexchange.com/questions/3262907
-/

namespace OMA.S_mse_3262907

theorem main : ¬ ∀ (A B C : Set ℕ), (A \ B) ∩ (C \ B) = A \ (B ∪ C) := by
  sorry

end OMA.S_mse_3262907
