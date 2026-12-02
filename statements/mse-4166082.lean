import Mathlib

/-!
# Arranging five people in three rooms, at most three per room

In how many ways can `5` (distinguishable) people be placed in `3` rooms with at most `3` per room?
Placements are functions `Fin 5 → Fin 3`. The count is `210`.

Source: https://math.stackexchange.com/questions/4166082
-/

namespace OMA.S_mse_4166082

theorem main : ((Finset.univ : Finset (Fin 5 → Fin 3)).filter (fun f =>
    ∀ r : Fin 3, (Finset.univ.filter (fun i => f i = r)).card ≤ 3)).card = 210 := by
  sorry

end OMA.S_mse_4166082
