import OMAReductions.R_mo_83550_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_83550_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := h (b * Real.pi / 2)
  refine ⟨N, fun n hn => ?_⟩
  have hπ := Real.pi_pos
  set m : ℤ := round ((n : ℝ) / Real.pi) with hm
  have hr : |(n : ℝ) / Real.pi - m| ≤ 1 / 2 := abs_sub_round _
  set y : ℝ := (n : ℝ) - m * Real.pi with hy
  have hy1 : y = Real.pi * ((n : ℝ) / Real.pi - m) := by
    rw [hy]; field_simp
  have hya : |y| ≤ Real.pi / 2 := by
    rw [hy1, abs_mul, abs_of_pos hπ]
    nlinarith
  have hsin : |Real.sin n| = |Real.sin y| := by
    have : Real.sin y = (-1) ^ m * Real.sin n := Real.sin_sub_int_mul_pi _ _
    rw [this, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hb : 2 / Real.pi * |y| ≤ |Real.sin y| := by
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_of_nonneg h0]))]
      exact Real.mul_le_sin h0 (by rwa [abs_of_nonneg h0] at hya)
    · have h1 : 0 ≤ -y := by linarith
      have h2 : -y ≤ Real.pi / 2 := by
        have := hya; rw [abs_of_nonpos h0] at this; exact this
      have := Real.mul_le_sin h1 h2
      rw [Real.sin_neg] at this
      have h3 : 0 ≤ 2 / Real.pi * -y := mul_nonneg (by positivity) h1
      rw [abs_of_nonpos h0, abs_of_nonpos (by linarith : Real.sin y ≤ 0)]
      linarith
  have key := hN n hn m
  rw [hsin]
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  calc b = 2 / Real.pi * (b * Real.pi / 2) := by field_simp
    _ ≤ 2 / Real.pi * ((n : ℝ) ^ 2 * |y|) := by gcongr
    _ = (n : ℝ) ^ 2 * (2 / Real.pi * |y|) := by ring
    _ ≤ (n : ℝ) ^ 2 * |Real.sin y| := by gcongr
