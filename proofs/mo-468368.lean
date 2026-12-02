import OMAStatements.S_mo_468368
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hone' : ‖(1 : H →L[ℂ] H)‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    exact hone
  have hfin : spectralRadius ℂ A ≠ ⊤ := by
    have h := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A 0
    refine ne_top_of_le_ne_top ?_ h
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
  constructor
  · intro h
    have hlt : (spectralRadius ℂ A).toReal < ‖A‖ := by linarith
    have hApos : 0 < ‖A‖ := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
    have hlt' : spectralRadius ℂ A < ENNReal.ofReal ‖A‖ := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hApos).2 hlt
    have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
    have hev := ht.eventually (gt_mem_nhds hlt')
    obtain ⟨n, hn, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
    refine ⟨n, hn1, ?_⟩
    have h1 : ‖A ^ n‖ ^ (1 / (n : ℝ)) < ‖A‖ := (ENNReal.ofReal_lt_ofReal_iff hApos).1 hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : (‖A ^ n‖ ^ (1 / (n : ℝ))) ^ n < ‖A‖ ^ n :=
      pow_lt_pow_left₀ h1 (by positivity) (by omega)
    have e : (‖A ^ n‖ ^ (1 / (n : ℝ))) ^ n = ‖A ^ n‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ hn0,
        Real.rpow_one]
    rw [e] at h2
    exact h2
  · rintro ⟨n, hn, hlt⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m
    have hexp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h3' : ‖A ^ (m + 1)‖₊ < ‖A‖₊ ^ (m + 1) := by
      rw [← NNReal.coe_lt_coe]
      push_cast
      exact hlt
    have h3 : (‖A ^ (m + 1)‖₊ : ENNReal) < ((‖A‖₊ : ENNReal)) ^ (m + 1) := by
      rw [← ENNReal.coe_pow, ENNReal.coe_lt_coe]
      exact h3'
    have h4 := ENNReal.rpow_lt_rpow h3 hexp
    have e : (((‖A‖₊ : ENNReal)) ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) = (‖A‖₊ : ENNReal) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_add, Nat.cast_one,
        mul_one_div_cancel (by positivity), ENNReal.rpow_one]
    rw [e] at h4
    have h2 : (‖(1 : H →L[ℂ] H)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1)) ≤ 1 :=
      ENNReal.rpow_le_one (ENNReal.coe_le_one_iff.2 hone') hexp.le
    have h5 : spectralRadius ℂ A < (‖A‖₊ : ENNReal) :=
      lt_of_le_of_lt (h.trans ((mul_le_mul' le_rfl h2).trans_eq (mul_one _))) h4
    have h6 := (ENNReal.toReal_lt_toReal hfin ENNReal.coe_ne_top).2 h5
    rw [ENNReal.coe_toReal, coe_nnnorm] at h6
    linarith
