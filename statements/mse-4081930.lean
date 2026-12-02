import Mathlib

/-!
# Number of transitive relations on a 3-element set

The question asks how many transitive relations there are on a set of `3` elements.
Formalized here: the number of Boolean-valued relations `r` on `Fin 3` that are transitive is `171`.

Source: https://math.stackexchange.com/questions/4081930
-/

namespace OMA.S_mse_4081930

theorem main : Fintype.card {r : Fin 3 → Fin 3 → Bool // ∀ a b c, r a b = true → r b c = true → r a c = true} = 171 := by
  sorry

end OMA.S_mse_4081930
