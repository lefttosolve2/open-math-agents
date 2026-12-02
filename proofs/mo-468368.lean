import OMAStatements.S_mo_468368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  have hone : (‖(1 : H →L[ℂ] H)‖₊ : ENNReal) ≤ 1 := by
    have : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact_mod_cast this
  -- bound r ≤ ‖A^n‖^(1/n)
  have hbound : ∀ m : ℕ, spectralRadius ℂ A ≤
      (‖A ^ (m + 1)‖₊ : ENNReal) ^ (1 / (m + 1) : ℝ) := by
    intro m
    refine (spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m).trans ?_
    have hp : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
    calc _ ≤ (‖A ^ (m + 1)‖₊ : ENNReal) ^ (1 / (m + 1) : ℝ) * 1 :=
          by gcongr; exact ENNReal.rpow_le_one hone hp
      _ = _ := mul_one _
  have hfin : spectralRadius ℂ A ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hbound 0)
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
  constructor
  · intro h
    have hlt : spectralRadius ℂ A < (‖A‖₊ : ENNReal) := by
      have h1 : spectralRadius ℂ A < ENNReal.ofReal ‖A‖ :=
        (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr (by linarith)
      simpa [ENNReal.ofReal, Real.toNNReal_coe] using h1
    have hev := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A).eventually_lt_const hlt
    obtain ⟨n, hn⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    obtain ⟨h1, h2⟩ := hn
    refine ⟨n, h2, ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast h2
    have h3 := ENNReal.rpow_lt_rpow h1 hnpos
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hnpos.ne', ENNReal.rpow_one,
      ENNReal.rpow_natCast] at h3
    have h4 : ‖A ^ n‖₊ < ‖A‖₊ ^ n := by exact_mod_cast h3
    exact_mod_cast h4
  · rintro ⟨n, hn, h⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h4 : ‖A ^ (m + 1)‖₊ < ‖A‖₊ ^ (m + 1) := by exact_mod_cast h
    have h5 : (‖A ^ (m + 1)‖₊ : ENNReal) < (‖A‖₊ : ENNReal) ^ (m + 1) := by exact_mod_cast h4
    have hp : (0 : ℝ) < 1 / (m + 1) := by positivity
    have h6 := ENNReal.rpow_lt_rpow h5 hp
    have h7 : ((‖A‖₊ : ENNReal) ^ (m + 1)) ^ (1 / (m + 1) : ℝ) = (‖A‖₊ : ENNReal) := by
      rw [one_div]
      have := ENNReal.pow_rpow_inv_natCast (n := m + 1) (by omega) (‖A‖₊ : ENNReal)
      simpa using this
    rw [h7] at h6
    have hlt := (hbound m).trans_lt h6
    have := ENNReal.toReal_strict_mono ENNReal.coe_ne_top hlt
    simp at this
    linarith

