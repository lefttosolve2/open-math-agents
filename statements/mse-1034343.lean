import Mathlib

/-!
# W ∩ W^⊥ = {0}

The question asks to prove `W ∩ W^⊥ = {0}`.
Formalized here: for a subspace `W` of a real inner product space, `W ⊓ W.orthogonal = ⊥`.

Source: https://math.stackexchange.com/questions/1034343
-/

namespace OMA.S_mse_1034343

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Submodule ℝ E), W ⊓ W.orthogonal = ⊥ := by
  sorry

end OMA.S_mse_1034343
