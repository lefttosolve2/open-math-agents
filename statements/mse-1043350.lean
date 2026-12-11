import Mathlib

/-!
# An infinite set is equipotent to its cartesian square

The question asks for a proof that an infinite set `C` is equipotent to `C × C`.
Formalized here: for an infinite type `C`, there is an equivalence `C ≃ C × C`.

Source: https://math.stackexchange.com/questions/1043350
-/

namespace OMA.S_mse_1043350

theorem main : ∀ (C : Type) [Infinite C], Nonempty (C ≃ C × C) := by
  sorry

end OMA.S_mse_1043350
