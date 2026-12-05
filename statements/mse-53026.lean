import Mathlib

/-!
# In a finite abelian group the square of the product of all elements is e

The question: let `G = {e, a₁, …, aₙ}` be a finite abelian group. Prove that `(a₁a₂⋯aₙ)² = e`. Since `e` does not change the product, this is the statement that the product of all elements of `G` squares to the identity. The proof pairs each element with its inverse.

Source: https://math.stackexchange.com/questions/53026
-/

namespace OMA.S_mse_53026

theorem main : ∀ (G : Type*) [CommGroup G] [Fintype G], (∏ x : G, x) ^ 2 = 1 := by
  sorry

end OMA.S_mse_53026
