import OMAStatements.S_mo_468368

open Filter
open scoped Topology NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  have hOne : (‖(1 : H →L[ℂ] H)‖₊ : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H))
  have hbound (n : ℕ) :
      spectralRadius ℂ A ≤ ENNReal.ofReal (‖A ^ (n + 1)‖ ^ (1 / (n + 1) : ℝ)) := by
    have hfactor : (‖(1 : H →L[ℂ] H)‖₊ : ℝ≥0∞) ^ (1 / (n + 1) : ℝ) ≤ 1 := by
      simpa using ENNReal.monotone_rpow_of_nonneg (by positivity : 0 ≤ (1 / (n + 1) : ℝ)) hOne
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      ofReal_norm]
    calc
      spectralRadius ℂ A ≤ _ := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A n
      _ ≤ _ := mul_le_of_le_one_right' hfactor
  have hfin : spectralRadius ℂ A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 0)
  have hroot (n : ℕ) (hn : 0 < n) :
      ‖A ^ n‖ ^ (1 / n : ℝ) < ‖A‖ ↔ ‖A ^ n‖ < ‖A‖ ^ n := by
    have he := Real.pow_rpow_inv_natCast (norm_nonneg A) hn.ne'
    rw [← one_div] at he
    calc
      ‖A ^ n‖ ^ (1 / n : ℝ) < ‖A‖ ↔
          ‖A ^ n‖ ^ (1 / n : ℝ) < (‖A‖ ^ n) ^ (1 / n : ℝ) := by rw [he]
      _ ↔ _ := Real.rpow_lt_rpow_iff (norm_nonneg _) (by positivity) (by positivity)
  rw [sub_pos, ← ENNReal.lt_ofReal_iff_toReal_lt hfin]
  constructor
  · intro h
    have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually
      (Iio_mem_nhds h)
    obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and hev).exists
    exact ⟨n, hn, (hroot n hn).mp
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hlt)⟩
  · rintro ⟨n, hn, hlt⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (hbound n).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
      ((by simpa [Nat.cast_succ] using (hroot _ hn).mpr hlt)))
