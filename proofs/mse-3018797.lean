import OMAStatements.S_mse_3018797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3018797.main := by
  intro k
  have e : k ^ 5 + 3 = (k ^ 2 + 1) * (k ^ 3 - k) + (k + 3) := by ring
  rw [e, dvd_add_right (dvd_mul_right _ _)]
  constructor
  · intro h
    rcases eq_or_ne (k + 3) 0 with h0 | h0
    · left; linarith
    · rcases lt_or_gt_of_ne h0 with hn | hp
      · have := Int.le_of_dvd (by linarith) ((dvd_neg).mpr h)
        exfalso
        nlinarith [sq_nonneg (2 * k + 1)]
      · have := Int.le_of_dvd hp h
        have h1 : -1 ≤ k := by nlinarith
        have h2 : k ≤ 2 := by nlinarith
        interval_cases k <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num
