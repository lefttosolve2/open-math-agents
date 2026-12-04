import OMAStatements.S_mo_148548

open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a hd hscale ha0 hrad
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let q := FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a)
  have hnorm_ofScalars : ∀ (c : ℕ → ℂ) (k : ℕ),
      ‖FormalMultilinearSeries.ofScalars ℂ c k‖ = ‖c k‖ := by
    intro c k
    have h : FormalMultilinearSeries.ofScalars ℂ c k =
        ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (c k) := by
      ext v
      simp [FormalMultilinearSeries.ofScalars_apply_eq, ContinuousMultilinearMap.mkPiRing_apply]
    rw [h, ContinuousMultilinearMap.norm_mkPiRing]
  have hq_rad : 1 ≤ q.radius := by
    by_contra hnot
    have hlt1 : q.radius < 1 := lt_of_not_ge hnot
    -- Pick r : ℝ≥0 with q.radius < r < 1
    have hq_ne_top : q.radius ≠ ⊤ := ne_top_of_lt hlt1
    let r0 : ℝ := q.radius.toReal
    have hr0_lt : r0 < 1 := by
      have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt1
      simpa [r0] using this
    let r : ℝ≥0 := ⟨(r0 + 1) / 2, by positivity⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have h0 : (0 : ℝ) ≤ r0 := ENNReal.toReal_nonneg
      change 0 < (r0 + 1) / 2
      linarith
    have hr_gt_q : q.radius < (r : ℝ≥0∞) := by
      have : r0 < (r : ℝ) := by change r0 < (r0 + 1) / 2; linarith
      rw [← ENNReal.ofReal_toReal hq_ne_top]
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr this
    have hr_lt1 : (r : ℝ≥0∞) < 1 := by
      have : (r : ℝ) < 1 := by change (r0 + 1) / 2 < 1; linarith
      exact_mod_cast this
    let s : ℝ≥0 := ⟨Real.sqrt (r : ℝ), Real.sqrt_nonneg _⟩
    have hs_pos : (0 : ℝ) < (s : ℝ) := Real.sqrt_pos.mpr hr_pos
    have hs_sq : (s : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have hs_lt1 : (s : ℝ≥0∞) < 1 := by
      have : (s : ℝ) < 1 := by
        change Real.sqrt (r : ℝ) < 1
        have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr_lt1
        rw [Real.sqrt_lt' zero_lt_one]
        simpa using hr1
      exact_mod_cast this
    have hs_lt_p : (s : ℝ≥0∞) < p.radius := lt_of_lt_of_le hs_lt1 hrad
    have hsum_p : Summable (fun k => ‖p k‖ * (s : ℝ) ^ k) :=
      p.summable_norm_mul_pow hs_lt_p
    have hbdd_p : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖p k‖ * (s : ℝ) ^ k ≤ C := by
      obtain ⟨C, hC⟩ := hsum_p.tendsto_atTop_zero.bddAbove_range
      refine ⟨max C 0, le_max_right _ _, fun k => ?_⟩
      exact le_trans (hC ⟨k, rfl⟩) (le_max_left _ _)
    obtain ⟨C, hC0, hC⟩ := hbdd_p
    -- Bound ‖q k‖ * r^k ≤ (scale * s)^d * C^2 for all k
    have hle_q : (r : ℝ≥0∞) ≤ q.radius := by
      apply FormalMultilinearSeries.le_radius_of_bound q ((scale * (s : ℝ)) ^ d * C ^ 2)
      intro k
      have hqk : ‖q k‖ = ‖OMA.S_mo_148548.lagged d scale a k‖ := hnorm_ofScalars _ k
      rw [hqk]
      unfold OMA.S_mo_148548.lagged
      split_ifs with hdk
      · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale,
          norm_star]
        have hpk : ‖a k‖ * (s : ℝ) ^ k ≤ C := by
          have := hC k; rwa [show ‖p k‖ = ‖a k‖ from hnorm_ofScalars a k] at this
        have hpkd : ‖a (k - d)‖ * (s : ℝ) ^ (k - d) ≤ C := by
          have := hC (k - d); rwa [show ‖p (k - d)‖ = ‖a (k - d)‖ from hnorm_ofScalars a (k - d)] at this
        have hrpow : (r : ℝ) ^ k = (s : ℝ) ^ k * (s : ℝ) ^ (k - d) * (s : ℝ) ^ d := by
          rw [← hs_sq, ← pow_mul, ← pow_add, ← pow_add]
          congr 1; omega
        have hcalc : scale ^ d * ‖a k‖ * ‖a (k - d)‖ * (r : ℝ) ^ k =
            (scale * (s : ℝ)) ^ d * (‖a k‖ * (s : ℝ) ^ k) * (‖a (k - d)‖ * (s : ℝ) ^ (k - d)) := by
          rw [hrpow, mul_pow]
          ring
        rw [hcalc]
        have h1 : 0 ≤ (scale * (s : ℝ)) ^ d := by positivity
        have h2 : (‖a k‖ * (s : ℝ) ^ k) * (‖a (k - d)‖ * (s : ℝ) ^ (k - d)) ≤ C * C :=
          mul_le_mul hpk hpkd (by positivity) hC0
        calc (scale * (s : ℝ)) ^ d * (‖a k‖ * (s : ℝ) ^ k) * (‖a (k - d)‖ * (s : ℝ) ^ (k - d))
            = (scale * (s : ℝ)) ^ d * ((‖a k‖ * (s : ℝ) ^ k) * (‖a (k - d)‖ * (s : ℝ) ^ (k - d))) := by ring
          _ ≤ (scale * (s : ℝ)) ^ d * (C * C) := mul_le_mul_of_nonneg_left h2 h1
          _ = (scale * (s : ℝ)) ^ d * C ^ 2 := by rw [sq]
      · rw [norm_zero, zero_mul]
        positivity
    exact not_lt_of_ge hle_q hr_gt_q
  refine ⟨hq_rad, ?_⟩
  have hfps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := ℂ)
      (OMA.S_mo_148548.lagged d scale a)) q 0 1 := by
    have h0 := q.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hq_rad)
    have hmono := h0.mono zero_lt_one hq_rad
    simpa [q, FormalMultilinearSeries.ofScalarsSum] using hmono
  exact hfps.analyticOnNhd
