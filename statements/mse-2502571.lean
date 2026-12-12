import Mathlib

/-!
# Integer solutions of a1 + ... + a5 = 10 with 2 ≤ ak ≤ 6

The number of integer solutions of `a₁ + … + a₅ = 10` with `2 ≤ aₖ ≤ 6` is `1`. Solutions are coded
as functions `Fin 5 → Fin 5` with `aₖ = f k + 2`.

Source: https://math.stackexchange.com/questions/2502571
-/

namespace OMA.S_mse_2502571

theorem main : ((Finset.univ : Finset (Fin 5 → Fin 5)).filter (fun f => ∑ i, ((f i : ℕ) + 2) = 10)).card = 1 := by
  sorry

end OMA.S_mse_2502571
