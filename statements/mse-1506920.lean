import Mathlib

/-!
# Dimension formula for the sum of subspaces

The question asks for the dimension formula for a sum of subspaces.
Formalized here: for subspaces `s t` of a finite-dimensional space `V`, `dim (s + t) + dim (s ∩ t) = dim s + dim t`.

Source: https://math.stackexchange.com/questions/1506920
-/

namespace OMA.S_mse_1506920

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (s t : Submodule K V), Module.finrank K ↥(s ⊔ t) + Module.finrank K ↥(s ⊓ t) = Module.finrank K ↥s + Module.finrank K ↥t := by
  sorry

end OMA.S_mse_1506920
