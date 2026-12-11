import OMAStatements.S_mse_391454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_391454.main := by
  have hs2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · have h7 : Real.sqrt 6 ^ 7 = 216 * Real.sqrt 6 := by
      have : Real.sqrt 6 ^ 7 = (Real.sqrt 6 ^ 2) ^ 3 * Real.sqrt 6 := by ring
      rw [this, hs2]
      norm_num
    refine ⟨-Real.sqrt 6 / 6, -Real.sqrt 6 / 6, Real.sqrt 6 / 3, by ring, by linear_combination (1 / 6) * hs2, ?_⟩
    linear_combination (-7 / 15552) * h7
  · rintro v ⟨x, y, z, h1, h2, rfl⟩
    have hz : z = -x - y := by linarith
    subst hz
    have hq : x ^ 2 + x * y + y ^ 2 = 1 / 2 := by linear_combination h2 / 2
    have hdisc : 27 * (x * y * (-x - y)) ^ 2 ≤ 4 * (x ^ 2 + x * y + y ^ 2) ^ 3 := by
      nlinarith [sq_nonneg ((x - y) * (y - (-x - y)) * ((-x - y) - x))]
    rw [hq] at hdisc
    have hval : x ^ 7 + y ^ 7 + (-x - y) ^ 7 = 7 * (x ^ 2 + x * y + y ^ 2) ^ 2 * (x * y * (-x - y)) := by ring
    rw [hval, hq]
    have fin : ∀ e s : ℝ, 27 * e ^ 2 ≤ 4 * (1 / 2) ^ 3 → s ^ 2 = 6 → 0 < s → e ≤ s / 18 := by
      intro e s h1 h2 h3
      nlinarith
    have := fin _ _ hdisc hs2 hs0
    nlinarith
