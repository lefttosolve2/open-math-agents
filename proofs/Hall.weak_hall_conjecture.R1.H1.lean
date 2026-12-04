import OMAReductions.R_Hall_weak_hall_conjecture_R1
import Mathlib

-- Step Hall.weak_hall_conjecture.R1.H1: hypothesis H1 of reduction Hall.weak_hall_conjecture.R1
-- Credit: @muhuuh
-- Keep C' = min C (1/2). For x ≠ 0 we have |x| ≥ 1, so |x|^(1/2 - ε) ≤ |x|^(1/2) and the bound weakens.
-- For x = 0, y² ≠ 0 forces |y²| ≥ 1, while C' · 0^(1/2 - ε) ≤ C' ≤ 1/2.

theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R1.H1 := by
  rintro ⟨C, hC, hI⟩ ε hε
  refine ⟨min C 2⁻¹, lt_min hC (by norm_num), fun x y h => ?_⟩
  have := hI x y h
  have := min_le_left C 2⁻¹
  have := min_le_right C 2⁻¹
  rcases eq_or_ne x 0 with rfl | hx
  · have : (1 : ℝ) ≤ ((|y ^ 2 - 0 ^ 3| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
    rw [Int.cast_zero, abs_zero]
    have h2 := mul_le_mul_of_nonneg_left (Real.zero_rpow_le_one (2⁻¹ - ε)) (lt_min hC (by norm_num : (0 : ℝ) < 2⁻¹)).le
    exact h2.trans_lt (lt_of_lt_of_le (by linarith) this)
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
    have := Real.rpow_le_rpow_of_exponent_le h1 (show 2⁻¹ - ε ≤ 2⁻¹ by linarith)
    have := Real.rpow_nonneg (abs_nonneg (x : ℝ)) (2⁻¹ - ε)
    nlinarith
