import OMAStatements.S_mse_2460156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2460156.main := by
  intro n
  have e : n ^ 2 - 7 * n + 10 = (n - 3) * (n - 4) - 2 := by ring
  rw [e, dvd_sub_right (dvd_mul_right _ _)]
  constructor
  · intro h
    have hb := Int.le_of_dvd (by norm_num) h
    have hb2 : -(n - 3) ≤ 2 := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr h)
    have h1 : 1 ≤ n := by linarith
    have h5 : n ≤ 5 := by linarith
    interval_cases n
    · left; rfl
    · right; left; rfl
    · exfalso; simp at h
    · right; right; left; rfl
    · right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num
