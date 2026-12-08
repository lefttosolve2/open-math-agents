import Mathlib

/-!
# √(n + 1000) − √n → 0

The question: why does `aₙ = √(n + 1000) − √n` converge to `0`, when both terms tend to infinity? Stated: the sequence tends to `0`. Rationalising, `aₙ = 1000/(√(n + 1000) + √n)`, and the denominator tends to infinity.

Source: https://math.stackexchange.com/questions/269337
-/

namespace OMA.S_mse_269337

theorem main : Filter.Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1000) - Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_269337
