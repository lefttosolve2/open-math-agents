import Mathlib

/-!
# An infinite set has a proper infinite subset

The question asks for a proof that an infinite set `A` has a proper infinite subset.
Formalized here: for an infinite type `α`, there is a set `S` with `S ⊂ univ` and `S.Infinite`.

Source: https://math.stackexchange.com/questions/4337007
-/

namespace OMA.S_mse_4337007

theorem main : ∀ (α : Type) [Infinite α], ∃ S : Set α, S ⊂ Set.univ ∧ S.Infinite := by
  sorry

end OMA.S_mse_4337007
