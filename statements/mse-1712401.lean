import Mathlib

/-!
# 1/n! → 0

The question: prove the sequence `1/n!` converges to `0`. Stated for natural `n` with real values. `0 ≤ 1/n! ≤ 1/n` for `n ≥ 1` because `n ≤ n!`, and `1/n → 0`.

Source: https://math.stackexchange.com/questions/1712401
-/

namespace OMA.S_mse_1712401

theorem main : Filter.Tendsto (fun n : ℕ => 1 / (Nat.factorial n : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1712401
