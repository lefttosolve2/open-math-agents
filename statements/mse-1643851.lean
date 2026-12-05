import Mathlib

/-!
# Bit strings of length 8 that begin and end with 1

The question asks how many bit strings of length `8` begin and end with a `1`.
Formalized here: there are `64` of them.

Source: https://math.stackexchange.com/questions/1643851
-/

namespace OMA.S_mse_1643851

theorem main : Fintype.card {s : Fin 8 → Bool // s 0 = true ∧ s 7 = true} = 64 := by
  sorry

end OMA.S_mse_1643851
