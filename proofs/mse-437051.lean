import OMAStatements.S_mse_437051
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_437051.main := by
  intro G _ a ha g
  have h5 : a ^ 5 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have h6 : (a ^ 3) ^ 2 = a := by
    rw [← pow_mul, show 3 * 2 = 5 + 1 by norm_num, pow_succ, h5, one_mul]
  constructor
  · intro h
    have hc : Commute g a := h
    exact (hc.pow_right 3).eq
  · intro h
    have hc : Commute g (a ^ 3) := h
    have h7 := (hc.pow_right 2).eq
    rwa [h6] at h7
