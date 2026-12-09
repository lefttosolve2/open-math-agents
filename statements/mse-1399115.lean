import Mathlib

/-!
# The series of (n+1)/((n+2) n!) converges

The question asks to show that `∑_{n≥1} (n+1)/((n+2) n!)` converges.
Formalized here as summability over `ℝ` (the terms are positive), with the index shifted to start at 0: the `n`-th term is the original term at `n + 1`, namely `(n+2)/((n+3) (n+1)!)`.

Source: https://math.stackexchange.com/questions/1399115
-/

namespace OMA.S_mse_1399115

theorem main : Summable (fun n : ℕ => ((n : ℝ) + 2) / (((n : ℝ) + 3) * (((n + 1).factorial : ℕ) : ℝ))) := by
  sorry

end OMA.S_mse_1399115
