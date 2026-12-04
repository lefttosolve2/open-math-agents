import Mathlib

/-!
# The series of log(1 + 1/n^2) converges

The question asks whether `∑_{n ≥ 1} log(1 + 1/n²)` converges.
Formalized here as the answer: the series is summable (indexed from `n = 0` with `n + 1` in place of `n`).

Source: https://math.stackexchange.com/questions/1011055
-/

namespace OMA.S_mse_1011055

theorem main : Summable (fun n : ℕ => Real.log (1 + 1 / ((n : ℝ) + 1) ^ 2)) := by
  sorry

end OMA.S_mse_1011055
