import Mathlib

/-!
# Each vector of a set lies in the span of that set

The question asks why every vector of a linearly independent set can be expressed in the span of that set.
Formalized here: for a set `s` of vectors in a vector space, every `v ∈ s` lies in `span s`.

Source: https://math.stackexchange.com/questions/2432496
-/

namespace OMA.S_mse_2432496

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (s : Set V) (v : V), v ∈ s →
    v ∈ Submodule.span K s := by
  sorry

end OMA.S_mse_2432496
