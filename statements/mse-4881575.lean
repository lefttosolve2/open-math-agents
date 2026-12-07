import Mathlib

/-!
# If U ≤ W ≤ V, there is a subspace X with W + X = V and W ∩ X = U

The question: `W` and `U` are subspaces of `V` with `U ⊆ W`; show there is a subspace `X` of `V` with `W + X = V` and `W ∩ X = U`. Any field, any dimension. Take a complement `C` of `W` and `X = U + C`: then `W + X = W + C = V`, and by the modular law `W ∩ (U + C) = U + (W ∩ C) = U`.

Source: https://math.stackexchange.com/questions/4881575
-/

namespace OMA.S_mse_4881575

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V), U ≤ W → ∃ X : Submodule K V, W ⊔ X = ⊤ ∧ W ⊓ X = U := by
  sorry

end OMA.S_mse_4881575
