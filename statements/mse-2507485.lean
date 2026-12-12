import Mathlib

/-!
# A family containing the zero vector is linearly dependent

The question asks for a proof that a set of vectors containing the zero vector is linearly dependent.
Formalized here: for a family `v : ι → V` of vectors over a field with `v i = 0` for some `i`, the family is not linearly independent.

Source: https://math.stackexchange.com/questions/2507485
-/

namespace OMA.S_mse_2507485

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (ι : Type) (v : ι → V) (i : ι), v i = 0 → ¬ LinearIndependent K v := by
  sorry

end OMA.S_mse_2507485
