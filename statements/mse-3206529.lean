import Mathlib

/-!
# Every set is a basis of some vector space

Let `X` be any set. There is a vector space `V` over a field `K` such that `X` is a basis of `V`.

Source: https://math.stackexchange.com/questions/3206529
-/

namespace OMA.S_mse_3206529

theorem main : ∀ (K : Type) [Field K] (X : Type),
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V), Nonempty (Module.Basis X K V) := by
  sorry

end OMA.S_mse_3206529
