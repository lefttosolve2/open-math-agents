import OMAReductions.R_mo_83550_R1

-- Step mo-83550.R1.H1: with m = round (n / π), |n - m π| <= π / 2, and Jordan's inequality gives
-- |sin n| = |sin (n - m π)| >= (2/π) |n - m π|; so n^2 |sin n| >= (2/π) n^2 |n - m π| >= b
-- once the Diophantine bound holds with C = b π / 2.
-- Credit: @umutakova7

open Filter

namespace OMA.P_mo_83550_R1_H1

/-- Jordan's inequality in absolute-value form on [-π/2, π/2]. -/
theorem jordan_abs (y : ℝ) (hy : |y| ≤ Real.pi / 2) :
    2 / Real.pi * |y| ≤ |Real.sin y| := by
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy ⊢
    exact (Real.mul_le_sin hy0 hy).trans (le_abs_self _)
  · rw [abs_of_nonpos hy0] at hy ⊢
    have h := Real.mul_le_sin (by linarith : 0 ≤ -y) hy
    rw [Real.sin_neg] at h
    exact h.trans (neg_le_abs _)

end OMA.P_mo_83550_R1_H1

theorem OMA.solution : OMA.R_mo_83550_R1.H1 := by
  intro h
  rw [tendsto_atTop]
  intro b
  have hpi := Real.pi_pos
  obtain ⟨N, hN⟩ := h (b * (Real.pi / 2))
  filter_upwards [eventually_ge_atTop N] with n hn
  set m : ℤ := round ((n : ℝ) / Real.pi) with hm
  have hround : |(n : ℝ) / Real.pi - m| ≤ 1 / 2 := abs_sub_round _
  have heq : (n : ℝ) - m * Real.pi = Real.pi * ((n : ℝ) / Real.pi - m) := by
    field_simp
  have hy : |(n : ℝ) - m * Real.pi| ≤ Real.pi / 2 := by
    rw [heq, abs_mul, abs_of_pos hpi]
    nlinarith [abs_nonneg ((n : ℝ) / Real.pi - m)]
  have hsin : |Real.sin n| = |Real.sin ((n : ℝ) - m * Real.pi)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hJ := OMA.P_mo_83550_R1_H1.jordan_abs _ hy
  have hC := hN n hn m
  have hb : b = 2 / Real.pi * (b * (Real.pi / 2)) := by
    field_simp
  calc b = 2 / Real.pi * (b * (Real.pi / 2)) := hb
    _ ≤ 2 / Real.pi * ((n : ℝ) ^ 2 * |(n : ℝ) - m * Real.pi|) := by gcongr
    _ = (n : ℝ) ^ 2 * (2 / Real.pi * |(n : ℝ) - m * Real.pi|) := by ring
    _ ≤ (n : ℝ) ^ 2 * |Real.sin ((n : ℝ) - m * Real.pi)| := by gcongr
    _ = (n : ℝ) ^ 2 * |Real.sin n| := by rw [hsin]
