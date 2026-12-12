import Mathlib

/-!
# Number of 4-element multisets from {a, b, c}

The question asks how many `4`-element multisets there are with elements from `{a, b, c}`; listing them gives `15`.
Formalized here: the type of multisets of size `4` over a 3-element type (`Sym (Fin 3) 4`) has `15` elements.

Source: https://math.stackexchange.com/questions/3751384
-/

namespace OMA.S_mse_3751384

theorem main : Nat.card (Sym (Fin 3) 4) = 15 := by
  sorry

end OMA.S_mse_3751384
