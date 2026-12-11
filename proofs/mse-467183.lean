import OMAStatements.S_mse_467183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_467183.main := by
  intro x y hx hy hxy
  obtain rfl : y = 1 - x := by linarith
  have ha : 0 ≤ Real.sqrt (x ^ 2 + 1) := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt ((1 - x) ^ 2 + 1) := Real.sqrt_nonneg _
  have ha2 : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hb2 : Real.sqrt ((1 - x) ^ 2 + 1) ^ 2 = (1 - x) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have L : ∀ u v : ℝ, 0 ≤ v → u ^ 2 ≤ v ^ 2 → u ≤ v := by
    intro u v hv h
    nlinarith [sq_nonneg (u - v)]
  have hab : 1 + x * (1 - x) ≤ Real.sqrt (x ^ 2 + 1) * Real.sqrt ((1 - x) ^ 2 + 1) := by
    apply L _ _ (mul_nonneg ha hb)
    rw [mul_pow, ha2, hb2]
    nlinarith [sq_nonneg (x - (1 - x))]
  have h5 : 5 ≤ (Real.sqrt (x ^ 2 + 1) + Real.sqrt ((1 - x) ^ 2 + 1)) ^ 2 := by
    nlinarith [ha2, hb2, hab]
  calc Real.sqrt 5 ≤ Real.sqrt ((Real.sqrt (x ^ 2 + 1) + Real.sqrt ((1 - x) ^ 2 + 1)) ^ 2) :=
        Real.sqrt_le_sqrt h5
    _ = Real.sqrt (x ^ 2 + 1) + Real.sqrt ((1 - x) ^ 2 + 1) := Real.sqrt_sq (add_nonneg ha hb)
