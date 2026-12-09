import OMAStatements.S_mse_344505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_344505.main := by
  intro x h1 h3 h9 h27
  have L : ∀ t : ℝ, Real.cos t ≠ 0 → Real.cos (3 * t) ≠ 0 →
      Real.sin t / Real.cos (3 * t) = (Real.tan (3 * t) - Real.tan t) / 2 := by
    intro t ht1 ht3
    have key : Real.sin (3 * t) * Real.cos t - Real.cos (3 * t) * Real.sin t = 2 * Real.sin t * Real.cos t := by
      rw [← Real.sin_sub, ← Real.sin_two_mul]
      congr 1
      ring
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_sub_div _ _ ht3 ht1, key, div_div,
      div_eq_div_iff ht3 (mul_ne_zero (mul_ne_zero ht3 ht1) two_ne_zero)]
    ring
  have t1 := L x h1 h3
  have t2 := L (3 * x) h3 (by rw [show 3 * (3 * x) = 9 * x by ring]; exact h9)
  have t3 := L (9 * x) h9 (by rw [show 3 * (9 * x) = 27 * x by ring]; exact h27)
  rw [show 3 * (3 * x) = 9 * x by ring] at t2
  rw [show 3 * (9 * x) = 27 * x by ring] at t3
  rw [t1, t2, t3]
  ring
