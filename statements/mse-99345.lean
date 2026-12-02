import Mathlib

/-!
# x_n → x implies sqrt(x_n) → sqrt(x)

The question asks for a proof that if `x_n → x` then `√x_n → √x`.
Formalized here: for a real sequence `u` with `u n → x`, `√(u n) → √x`.

Source: https://math.stackexchange.com/questions/99345
-/

namespace OMA.S_mse_99345

theorem main : ∀ (u : ℕ → ℝ) (x : ℝ), Filter.Tendsto u Filter.atTop (nhds x) → Filter.Tendsto (fun n => Real.sqrt (u n)) Filter.atTop (nhds (Real.sqrt x)) := by
  sorry

end OMA.S_mse_99345
