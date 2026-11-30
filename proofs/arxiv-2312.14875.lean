import OMAStatements.S_arxiv_2312_14875

-- Problem: arxiv-2312.14875 (statement written in this run, statements/arxiv-2312.14875.lean)
-- Credit: @julianibarz

open Filter Topology
open scoped ENNReal Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14875.main := by
  intro n G
  refine (tendsto_zero_iff_norm_tendsto_zero (f := fun k : ℕ => G ^ k) (a := atTop)).trans ?_
  constructor
  · intro h
    obtain ⟨k, hnorm, hk⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and
      (eventually_gt_atTop 0)).exists
    have hbound := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) G k hk.ne').trans
      (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) (G ^ k))
    have hnorm' : (‖G ^ k‖₊ : ℝ≥0∞) < 1 :=
      ENNReal.coe_lt_one_iff.mpr (NNReal.coe_lt_one.mp hnorm)
    by_contra! hr
    exact (not_lt_of_ge (one_le_pow₀ hr)) (hbound.trans_lt hnorm')
  · intro h
    obtain ⟨r, hr, hr₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hr_real : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_one_iff.mp hr₁)
    have hroot := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius G).eventually
      (gt_mem_nhds hr)
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr_real)
    filter_upwards [hroot, eventually_gt_atTop (0 : ℕ)] with k hk hk₀
    have hr_pos : 0 < (r : ℝ) := by
      exact NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (zero_le.trans_lt hr))
    have hroot_lt : ‖G ^ k‖ ^ (1 / (k : ℝ)) < (r : ℝ) := by
      apply (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp
      simpa only [ENNReal.ofReal_coe_nnreal] using hk
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (G ^ k)) _) hroot_lt.le
      (Nat.cast_nonneg (α := ℝ) k)
    simpa only [Real.rpow_natCast, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hk₀.ne']
      using hpow
