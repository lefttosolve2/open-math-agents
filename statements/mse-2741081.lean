import Mathlib

/-!
# Number of functions from the power set of a 4-set to {0,1}

The question asks how many functions there are with domain `P({1,2,3,4})` and codomain `{0,1}`. The
power set has `16` elements, so the answer is `2^16 = 65536`. Formalized here.

Source: https://math.stackexchange.com/questions/2741081
-/

namespace OMA.S_mse_2741081

theorem main : Fintype.card (Finset (Fin 4) → Fin 2) = 65536 := by
  sorry

end OMA.S_mse_2741081
