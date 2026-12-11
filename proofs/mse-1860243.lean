import OMAStatements.S_mse_1860243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1860243.main := by
  intro G _
  refine ⟨by simp, fun a b ha hb => ?_, fun a ha => by rwa [orderOf_inv]⟩
  rw [orderOf_dvd_iff_pow_eq_one] at ha hb ⊢
  rw [mul_pow, ha, hb, one_mul]
