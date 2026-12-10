import OMAStatements.S_mse_2069657
import Mathlib

open OMA.S_mse_2069657

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  refine ⟨?_, ?_⟩
  · intro a j ha h
    have hj : j ≠ 0 := by
      intro hj0
      rw [hj0, zero_div] at h
      exact one_div_ne_zero ha h
    have hj' : j = 432 / (a * (1 - a)) := by
      rw [← mul_one_div (432 : ℝ) (a * (1 - a)), h]
      ring
    have h2 : a * (1 - a) = 432 / j := by
      rw [hj']
      field_simp
    field_simp
    have : (1 - 2 * a) ^ 2 = 1 - 4 * (a * (1 - a)) := by ring
    rw [this, h2]
    field_simp
    ring
  · intro k hk
    have hpos : 0 < 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    set s := Real.sqrt (4 * k ^ 2 - 1728 ^ 2) with hs
    have hs2 : s ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := Real.sq_sqrt hpos.le
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hlt : s < -2 * k := by nlinarith
    have hd : d k = -(2 * k + s) / 1728 := rfl
    have hdpos : 0 < d k := by rw [hd]; linarith
    have hq : (d k) ^ 2 + (k / 432) * d k + 1 = 0 := by
      rw [hd]; field_simp; nlinarith
    refine ⟨hdpos, hq, ?_⟩
    have hne : d k ≠ 0 := hdpos.ne'
    field_simp
    linarith [hq]
