import Mathlib

/-!
# xₙ = c + 1/(nr) converges to c

The question: for `c ∈ ℝ` and a constant `r`, the sequence `xₙ = c + 1/(nr)`, `n ≥ 1`, has limit `c`. Added hypothesis: `r ≠ 0`, needed for `1/(nr)` to be defined. Indexed by `ℕ`; in Lean the `n = 0` term is `c`. Since `1/(nr) = (1/r)(1/n) → 0`.

Source: https://math.stackexchange.com/questions/2213065
-/

namespace OMA.S_mse_2213065

theorem main : ∀ c r : ℝ, r ≠ 0 → Filter.Tendsto (fun n : ℕ => c + 1 / (n * r)) Filter.atTop (nhds c) := by
  sorry

end OMA.S_mse_2213065
