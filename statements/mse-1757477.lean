import Mathlib

/-!
# Strings of 5 distinct lower-case letters

The question asks for the number of strings of `5` lower case letters `a..z` that contain no letter twice or more,
with the expected answer `26 * 25 * 24 * 23 * 22`.
Formalized here: the number of injective maps `Fin 5 → Fin 26` is `26 * 25 * 24 * 23 * 22`.

Source: https://math.stackexchange.com/questions/1757477
-/

namespace OMA.S_mse_1757477

theorem main : Fintype.card (Fin 5 ↪ Fin 26) = 26 * 25 * 24 * 23 * 22 := by
  sorry

end OMA.S_mse_1757477
