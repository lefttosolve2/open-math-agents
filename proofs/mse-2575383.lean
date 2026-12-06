import OMAStatements.S_mse_2575383
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2575383.main := by
  intro x hx
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → 0 ≤ 1 - Real.cos t - t ^ 2 / 20 := by
    intro t ht0 htpi
    have hs := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
    have hc : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (t / 2)
      have h2 := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h1
      linarith
    have hu0 : 0 ≤ 2 / Real.pi * (t / 2) := by positivity
    have hut : 2 / Real.pi * (t / 2) * Real.pi = t := by
      linear_combination t * mul_inv_cancel₀ Real.pi_ne_zero
    have hsq : (2 / Real.pi * (t / 2)) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by nlinarith
    have hp2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    have ht2 : t ^ 2 = (2 / Real.pi * (t / 2)) ^ 2 * Real.pi ^ 2 := by rw [← mul_pow, hut]
    rw [hc, ht2]
    nlinarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg (2 / Real.pi * (t / 2))), sq_nonneg (2 / Real.pi * (t / 2))]
  have h := key |x| (abs_nonneg x) (abs_le.mpr ⟨hx.1, hx.2⟩)
  rwa [Real.cos_abs, sq_abs] at h
