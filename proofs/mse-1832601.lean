import OMAStatements.S_mse_1832601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1832601.main := by
  intro f b c m h
  rw [Int.modEq_iff_dvd] at h ⊢
  exact dvd_trans h (Polynomial.sub_dvd_eval_sub c b f)
