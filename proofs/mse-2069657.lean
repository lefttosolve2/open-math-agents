import OMAStatements.S_mse_2069657
import Mathlib

open OMA.S_mse_2069657 in
theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  refine ⟨?_, ?_⟩
  · intro a j ha h
    have hj : j ≠ 0 := by
      rintro rfl
      rw [zero_div] at h
      exact one_div_ne_zero ha h
    have h2 : 432 = j * (a * (1 - a)) := by
      rw [div_eq_div_iff ha (by norm_num)] at h
      linarith
    rw [eq_div_iff hj]
    nlinarith
  · intro k hk
    have hs0 : 0 ≤ 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    set s := Real.sqrt (4 * k ^ 2 - 1728 ^ 2) with hs
    have hs2 : s ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := Real.sq_sqrt hs0
    have hsn : 0 ≤ s := Real.sqrt_nonneg _
    have hlt : s < -2 * k := by
      by_contra hc
      have : -2 * k ≤ s := not_lt.1 hc
      nlinarith
    have hd : d k = -(2 * k + s) / 1728 := rfl
    have hd0 : 0 < d k := by
      rw [hd]
      apply div_pos <;> linarith
    have hq : (d k) ^ 2 + (k / 432) * d k + 1 = 0 := by
      rw [hd]
      field_simp
      nlinarith
    refine ⟨hd0, hq, ?_⟩
    have hne : d k ≠ 0 := hd0.ne'
    field_simp
    nlinarith
