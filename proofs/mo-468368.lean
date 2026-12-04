import OMAStatements.S_mo_468368
import Mathlib

open Filter Topology
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  constructor
  · intro hgap
    have hlt : (spectralRadius ℂ A).toReal < ‖A‖ := sub_pos.mp hgap
    by_contra! hn
    have he : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) = ENNReal.ofReal ‖A‖ := by
      filter_upwards [eventually_ge_atTop 1] with n hpos
      have hnpos : 0 < n := hpos
      have hEq : ‖A ^ n‖ = ‖A‖ ^ n := le_antisymm (norm_pow_le' A hnpos) (hn n hnpos)
      have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
      rw [hEq, ← Real.rpow_natCast_mul (norm_nonneg A) n,
        show (n : ℝ) * (1 / n) = 1 by field_simp, Real.rpow_one]
    have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
    have heq : spectralRadius ℂ A = ENNReal.ofReal ‖A‖ :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he))
    rw [heq, ENNReal.toReal_ofReal (norm_nonneg _)] at hlt
    exact (lt_irrefl _) hlt
  · rintro ⟨n, hn, hstrict⟩
    by_cases hH : Subsingleton H
    · letI : Subsingleton H := hH
      have hA : A = 0 := Subsingleton.elim _ _
      simp [hA, zero_pow hn.ne'] at hstrict
    · letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
      have hr : (spectralRadius ℂ A) ^ n ≤ (‖A ^ n‖₊ : ℝ≥0∞) :=
        (spectrum.spectralRadius_pow_le A n hn.ne').trans (spectrum.spectralRadius_le_nnnorm (A ^ n))
      have hr' : (spectralRadius ℂ A).toReal ^ n ≤ ‖A ^ n‖ := by
        simpa only [ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm] using
          ENNReal.toReal_mono ENNReal.coe_ne_top hr
      apply sub_pos.mpr
      by_contra! h
      exact (hr'.trans_lt hstrict).not_ge (pow_le_pow_left₀ (norm_nonneg _) h _)
