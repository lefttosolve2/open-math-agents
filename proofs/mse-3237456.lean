import OMAStatements.S_mse_3237456
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3237456.main := by
  intro x y
  refine ⟨by nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)], ?_⟩
  constructor
  · intro h
    have h1 : (x - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]
    have h2 : (y - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]
    have h3 := (pow_eq_zero_iff two_ne_zero).mp h1
    have h4 := (pow_eq_zero_iff two_ne_zero).mp h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num
