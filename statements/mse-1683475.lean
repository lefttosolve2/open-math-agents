import Mathlib

/-!
# sin x + cos x ≥ 1 on [0, π/2]

The question asks how to prove `sin x + cos x ≥ 1` for `x ∈ [0, π/2]`.
Formalized here: the inequality for real `x` in that interval.

Source: https://math.stackexchange.com/questions/1683475
-/

namespace OMA.S_mse_1683475

theorem main : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → 1 ≤ Real.sin x + Real.cos x := by
  sorry

end OMA.S_mse_1683475
