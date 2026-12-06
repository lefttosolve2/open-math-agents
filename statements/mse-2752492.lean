import Mathlib

/-!
# If r + s√d is a root of x³ − 3x − 1, then 3r²s + s³d − 3s = 0 and r − s√d is a root

The question: `r`, `s`, `d` are rational and `√d` is irrational; if `r + s√d` is a root of `x³ − 3x − 1`, prove that `3r²s + s³d − 3s = 0` and that `r − s√d` is also a root. Expanding, `(r + s√d)³ − 3(r + s√d) − 1 = A + B√d` with `A = r³ + 3rs²d − 3r − 1` and `B = 3r²s + s³d − 3s`; if `B ≠ 0` then `√d = −A/B` is rational, so `B = 0` and then `A = 0`; and `(r − s√d)³ − 3(r − s√d) − 1 = A − B√d = 0`.

Source: https://math.stackexchange.com/questions/2752492
-/

namespace OMA.S_mse_2752492

theorem main : ∀ r s d : ℚ, Irrational (Real.sqrt d) → ((r : ℝ) + s * Real.sqrt d) ^ 3 - 3 * ((r : ℝ) + s * Real.sqrt d) - 1 = 0 → 3 * r ^ 2 * s + s ^ 3 * d - 3 * s = 0 ∧ ((r : ℝ) - s * Real.sqrt d) ^ 3 - 3 * ((r : ℝ) - s * Real.sqrt d) - 1 = 0 := by
  sorry

end OMA.S_mse_2752492
