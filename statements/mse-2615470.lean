import Mathlib

/-!
# ∑ (1/√(n+1) − 1/√(n+2)) over n ≥ 1 equals 1/√2

The question: show that `∑_{n=1}^∞ (1/√(n+1) − 1/√(n+2))` converges; it telescopes to `1/√2`. Here the index is shifted to start at `0`, so the `n`-th term is `1/√(n+2) − 1/√(n+3)`. The partial sum over `n < N` is `1/√2 − 1/√(N+2)`, and `1/√(N+2) → 0`.

Source: https://math.stackexchange.com/questions/2615470
-/

namespace OMA.S_mse_2615470

theorem main : HasSum (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 2) - 1 / Real.sqrt ((n : ℝ) + 3)) (1 / Real.sqrt 2) := by
  sorry

end OMA.S_mse_2615470
