import Mathlib

/-!
# If |a_n| → 0 then a_n → 0

The question asks for a proof that if the absolute value of a sequence converges to `0`, so does the sequence.
Formalized here: for a real sequence `a`.

Source: https://math.stackexchange.com/questions/2063459
-/

namespace OMA.S_mse_2063459

theorem main : ∀ a : ℕ → ℝ, Filter.Tendsto (fun n => |a n|) Filter.atTop (nhds 0) → Filter.Tendsto a Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2063459
