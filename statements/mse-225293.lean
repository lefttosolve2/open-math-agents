import Mathlib

/-!
# The image of a union is the union of the images

The question asks to show `⋃ f(A_i) = f(⋃ A_i)`.
Formalized here for a function and an indexed family of sets.

Source: https://math.stackexchange.com/questions/225293
-/

namespace OMA.S_mse_225293

theorem main : ∀ (α β ι : Type) (f : α → β) (A : ι → Set α), (⋃ i, f '' A i) = f '' (⋃ i, A i) := by
  sorry

end OMA.S_mse_225293
