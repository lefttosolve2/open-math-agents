import Mathlib

/-!
# ∑_{n ≥ 2} 1/ln n diverges

The question: decide whether `∑_{n=2}^∞ 1/ln n` converges. It diverges. The series is indexed from `0` with `n + 2` in place of `n`. Since `ln x ≤ x − 1`, each term is at least `1/(n+2)`, and the harmonic series diverges.

Source: https://math.stackexchange.com/questions/2717256
-/

namespace OMA.S_mse_2717256

theorem main : ¬ Summable (fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) := by
  sorry

end OMA.S_mse_2717256
