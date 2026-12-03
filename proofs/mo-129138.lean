import OMAStatements.S_mo_129138
import Mathlib

open OMA.S_mo_129138


theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  constructor
  · intro z hz
    have h1 : (1 : ℂ) - z ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [← h] at hz; simp at hz
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]
  · intro z w hz hw h
    have h1 : (1 : ℂ) - z ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [← h] at hz; simp at hz
    have h2 : (1 : ℂ) - w ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [← h] at hw; simp at hw
    rw [div_eq_div_iff h1 h2] at h
    linear_combination h
