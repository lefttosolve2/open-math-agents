import OMAStatements.S_mo_232048
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-232048`: if `X ^ 2 - y ^ 3 = 0` in `ℂ[[X]]`, then `y` has constant
term `0`, so `X ∣ y`, hence `X ^ 3 ∣ y ^ 3 = X ^ 2`, contradicting `coeff 2 (X ^ 2) = 1`. -/

open OMA.S_mo_232048

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : (PowerSeries.X : PowerSeries ℂ) ^ 2 = y ^ 3 := sub_eq_zero.mp hy
  have h0 : PowerSeries.constantCoeff y = 0 := by
    have hc := congrArg PowerSeries.constantCoeff h
    simp only [map_pow, PowerSeries.constantCoeff_X, zero_pow (by norm_num : 2 ≠ 0)] at hc
    exact eq_zero_of_pow_eq_zero hc.symm
  obtain ⟨z, rfl⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hdvd : (PowerSeries.X : PowerSeries ℂ) ^ 3 ∣ (PowerSeries.X : PowerSeries ℂ) ^ 2 := by
    refine ⟨z ^ 3, ?_⟩
    rw [h, mul_pow]
  have h2 := PowerSeries.X_pow_dvd_iff.mp hdvd 2 (by norm_num)
  rw [PowerSeries.coeff_X_pow_self] at h2
  exact one_ne_zero h2
