import Mathlib

/-!
# If Σ|a_k| converges, then a_k → 0

The question asks whether the terms `a_k` tend to `0` when `Σ|a_k|` converges.
Formalized here: for a real sequence `a`, if `k ↦ |a k|` is summable then `a` tends to `0`.

Source: https://math.stackexchange.com/questions/616383
-/

namespace OMA.S_mse_616383

theorem main : ∀ a : ℕ → ℝ, Summable (fun k => |a k|) → Filter.Tendsto a Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_616383
