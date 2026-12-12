import OMAStatements.S_mse_3267117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3267117.main := by
  have hns : ¬ IsSquare (10 : ℕ) := by
    rintro ⟨r, hr⟩
    have hr3 : r ≤ 3 := by nlinarith
    interval_cases r <;> omega
  have h10 : Irrational (Real.sqrt 10) := irrational_sqrt_ofNat_iff.mpr hns
  have hs : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rintro ⟨q, hq⟩
  apply h10
  refine ⟨(7 - q ^ 2) / 2, ?_⟩
  push_cast
  rw [hq]
  nlinarith [hs, h2, h5]
