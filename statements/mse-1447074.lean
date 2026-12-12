import Mathlib

/-!
# √c − √(c−1) ≥ √(c+1) − √c for c ≥ 1

The question asks to prove `√c − √(c − 1) ≥ √(c + 1) − √c` for all real `c ≥ 1`.

Source: https://math.stackexchange.com/questions/1447074
-/

namespace OMA.S_mse_1447074

theorem main : ∀ c : ℝ, 1 ≤ c → Real.sqrt c - Real.sqrt (c - 1) ≥ Real.sqrt (c + 1) - Real.sqrt c := by
  sorry

end OMA.S_mse_1447074
