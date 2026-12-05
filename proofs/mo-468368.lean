import OMAStatements.S_mo_468368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  have hone : (‖(1 : H →L[ℂ] H)‖₊ : ENNReal) ≤ 1 := by
    have h : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact_mod_cast h
  have hfin : spectralRadius ℂ A ≠ ⊤ := by
    have h1 := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A 0
    refine ne_top_of_le_ne_top ?_ h1
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
  have key : 0 < ‖A‖ - (spectralRadius ℂ A).toReal ↔
      spectralRadius ℂ A < (‖A‖₊ : ENNReal) := by
    rw [sub_pos, ← ENNReal.lt_ofReal_iff_toReal_lt hfin, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  rw [key]
  constructor
  · intro hlt
    have hG := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A
    have hev := (hG.eventually_lt_const hlt).and (Filter.eventually_gt_atTop 0)
    obtain ⟨n, hn, hn0⟩ := hev.exists
    refine ⟨n, hn0, ?_⟩
    have h2 := (ENNReal.pow_lt_pow_left_iff (Nat.pos_iff_ne_zero.1 hn0)).2 hn
    rw [one_div, ENNReal.rpow_inv_natCast_pow (Nat.pos_iff_ne_zero.1 hn0)] at h2
    exact_mod_cast h2
  · rintro ⟨n, hn0, hn⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.1 hn0)
    have h1 := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m
    have h3 : (‖A ^ (m + 1)‖₊ : ENNReal) < (‖A‖₊ : ENNReal) ^ (m + 1) := by exact_mod_cast hn
    have he : (1 / ((m : ℝ) + 1)) = (((m + 1 : ℕ) : ℝ))⁻¹ := by push_cast; rw [one_div]
    rw [he] at h1
    have hpos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
    have h4 : (‖A ^ (m + 1)‖₊ : ENNReal) ^ (((m + 1 : ℕ) : ℝ))⁻¹ < (‖A‖₊ : ENNReal) := by
      have h5 := ENNReal.rpow_lt_rpow h3 hpos
      rwa [ENNReal.pow_rpow_inv_natCast (Nat.add_one_ne_zero m)] at h5
    calc spectralRadius ℂ A ≤ _ := h1
      _ ≤ (‖A ^ (m + 1)‖₊ : ENNReal) ^ (((m + 1 : ℕ) : ℝ))⁻¹ * 1 := by
          gcongr
          exact ENNReal.rpow_le_one hone hpos.le
      _ < _ := by rw [mul_one]; exact h4
