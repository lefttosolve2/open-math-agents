import OMAStatements.S_mse_2692648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2692648.main := by
  rintro ⟨a, b, h⟩
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq0 : ((a : ℝ) + b * Real.sqrt 2) ^ 2 = 3 := by rw [h, h3]
  have hsq : (a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 + 2 * (a : ℝ) * b * Real.sqrt 2 = 3 := by
    linear_combination hsq0 - (b : ℝ) ^ 2 * h2
  by_cases hab : (a : ℝ) * b = 0
  · rcases mul_eq_zero.mp hab with ha | hb
    · have h6 : Irrational (Real.sqrt 6) := by
        rw [irrational_sqrt_ofNat_iff]
        rintro ⟨k, hk⟩
        have hk3 : k ≤ 3 := by nlinarith
        interval_cases k <;> omega
      apply h6
      refine ⟨2 * b, ?_⟩
      have e : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) 3]
        norm_num
      push_cast
      rw [e, ← h]
      linear_combination (-(b : ℝ)) * h2 - Real.sqrt 2 * ha
    · have h3i : Irrational (Real.sqrt 3) := by
        rw [irrational_sqrt_ofNat_iff]
        rintro ⟨k, hk⟩
        have hk3 : k ≤ 2 := by nlinarith
        interval_cases k <;> omega
      apply h3i
      refine ⟨a, ?_⟩
      rw [← h, hb]
      ring
  · apply irrational_sqrt_two
    refine ⟨(3 - a ^ 2 - 2 * b ^ 2) / (2 * a * b), ?_⟩
    have hne : (2 : ℝ) * a * b ≠ 0 := by
      intro h0
      apply hab
      linarith
    push_cast
    rw [div_eq_iff hne]
    linear_combination -hsq
