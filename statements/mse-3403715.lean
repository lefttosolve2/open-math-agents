import Mathlib

/-!
# Permutations of six elements with cycle structure (abc)(def)

The number of permutations of `{1, …, 6}` with cycle structure `(abc)(def)` is `40`.

Source: https://math.stackexchange.com/questions/3403715
-/

namespace OMA.S_mse_3403715

theorem main : ((Finset.univ : Finset (Equiv.Perm (Fin 6))).filter (fun σ => σ.cycleType = {3, 3})).card = 40 := by
  sorry

end OMA.S_mse_3403715
