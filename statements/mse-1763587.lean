import Mathlib

/-!
# A finite field extension E of F is simple

The question asks for a proof that if `E` is finite then `E = F(u)` for some `u ∈ E`.
Formalized here: for a finite field `E` that is an algebra over a field `F`, some `u` has `F(u) = E`.

Source: https://math.stackexchange.com/questions/1763587
-/

namespace OMA.S_mse_1763587

theorem main : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Finite E], ∃ u : E, IntermediateField.adjoin F {u} = ⊤ := by
  sorry

end OMA.S_mse_1763587
