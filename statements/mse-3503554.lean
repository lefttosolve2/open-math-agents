import Mathlib

/-!
# A singular combination of matrices with determinants of opposite signs

If `A` and `B` are `n × n` real matrices with `det A > 0` and `det B < 0`, then some real `t` makes
`tA + (1 - t)B` singular. Proved by the intermediate value theorem on `[0, 1]`.

Source: https://math.stackexchange.com/questions/3503554
-/

namespace OMA.S_mse_3503554

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), 0 < A.det → B.det < 0 →
    ∃ t : ℝ, (t • A + (1 - t) • B).det = 0 := by
  sorry

end OMA.S_mse_3503554
