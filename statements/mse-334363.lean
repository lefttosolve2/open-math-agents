import Mathlib

/-!
# If x_n → 2 then 1/x_n → 1/2

The question asks for a proof that `1/x_n → 1/2` when `x_n → 2`.
Formalized here: for a real sequence `x` tending to `2`, `fun n => 1 / x n` tends to `1 / 2`.

Source: https://math.stackexchange.com/questions/334363
-/

namespace OMA.S_mse_334363

theorem main : ∀ x : ℕ → ℝ, Filter.Tendsto x Filter.atTop (nhds 2) →
    Filter.Tendsto (fun n => 1 / x n) Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_mse_334363
