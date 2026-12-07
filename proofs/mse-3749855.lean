import OMAStatements.S_mse_3749855
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3749855.main := by
  intro a b c d
  have key : (a ^ 2 + b ^ 2 + c ^ 2) * (b ^ 2 + c ^ 2 + d ^ 2) - (a * b + b * c + c * d) ^ 2 = (a * c - b ^ 2) ^ 2 + (a * d - b * c) ^ 2 + (b * d - c ^ 2) ^ 2 := by
    ring
  constructor
  · intro h
    have h0 : (a * c - b ^ 2) ^ 2 + (a * d - b * c) ^ 2 + (b * d - c ^ 2) ^ 2 = 0 := by
      rw [← key, h, sub_self]
    have s1 := sq_nonneg (a * c - b ^ 2)
    have s2 := sq_nonneg (a * d - b * c)
    have s3 := sq_nonneg (b * d - c ^ 2)
    have e1 : a * c - b ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have e2 : a * d - b * c = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have e3 : b * d - c ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have e1 : a * c - b ^ 2 = 0 := by linarith
    have e2 : a * d - b * c = 0 := by linarith
    have e3 : b * d - c ^ 2 = 0 := by linarith
    linear_combination key + (a * c - b ^ 2) * e1 + (a * d - b * c) * e2 + (b * d - c ^ 2) * e3
