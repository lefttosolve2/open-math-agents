import Mathlib

/-!
# No permutation τ in S₆ has τ² = (1 2 3 4 5 6)

The question: show there is no permutation `τ` with `τ² = (123456)`. The 6-cycle on `{1, …, 6}` is written on `Fin 6` as `finRotate 6`, the cycle `0 ↦ 1 ↦ ⋯ ↦ 5 ↦ 0`. A square has sign `+1`, while a 6-cycle has sign `(−1)⁵ = −1`.

Source: https://math.stackexchange.com/questions/2450698
-/

namespace OMA.S_mse_2450698

theorem main : ¬ ∃ τ : Equiv.Perm (Fin 6), τ ^ 2 = finRotate 6 := by
  sorry

end OMA.S_mse_2450698
