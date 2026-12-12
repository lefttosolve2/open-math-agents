import Mathlib

/-!
# The terms ln(1 + 1/n) tend to 0 but their series diverges

The question: show that `∑_{n≥1} ln(1 + 1/n)` is a divergent series whose terms tend to `0`. The series is indexed from `n = 0` here; in Lean `1/0 = 0`, so the `n = 0` term is `ln 1 = 0` and nothing changes. The partial sums telescope: `∑_{n<N} ln(1 + 1/n) = ln N`, which tends to infinity.

Source: https://math.stackexchange.com/questions/2104389
-/

namespace OMA.S_mse_2104389

theorem main : Filter.Tendsto (fun n : ℕ => Real.log (1 + 1 / (n : ℝ))) Filter.atTop (nhds 0) ∧ ¬ Summable (fun n : ℕ => Real.log (1 + 1 / (n : ℝ))) := by
  sorry

end OMA.S_mse_2104389
