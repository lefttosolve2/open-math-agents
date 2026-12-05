import OMAStatements.S_mo_488320

open OMA.S_mo_488320 Filter MeasureTheory Set

private def bump (y : ℝ) : ℝ := max 0 (1 - |y|)

private theorem continuous_bump : Continuous bump :=
  continuous_const.max (continuous_const.sub continuous_abs)

private theorem bump_tendsto : Tendsto bump (cocompact ℝ) (nhds 0) := by
  apply tendsto_const_nhds.congr'
  have compact : (Icc (-1 : ℝ) 1)ᶜ ∈ cocompact ℝ := isCompact_Icc.compl_mem_cocompact
  filter_upwards [compact] with y hy
  have bound : 1 ≤ |y| := by
    by_contra! h
    exact hy (abs_le.mp h.le)
  exact (max_eq_left (sub_nonpos.mpr bound)).symm

private theorem positive_oscillation (c : ℝ) : 0 < ∫ y in (0 : ℝ)..1, |bump y - c| := by
  let f : ℝ → ℝ := fun y => |bump y - c|
  have cont : Continuous f := (continuous_bump.sub continuous_const).abs
  change 0 < ∫ y in (0 : ℝ)..1, f y
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y => abs_nonneg (bump y - c))
    (cont.intervalIntegrable 0 1)]
  refine ⟨by norm_num, ?_⟩
  have vanishes (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : bump y = 1 - y := by
    unfold bump
    rw [abs_of_pos hy.1, max_eq_right (sub_nonneg.mpr hy.2.le)]
  have positive (a b : ℝ) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
      (hf : ∀ y ∈ Ioo a b, f y ≠ 0) : 0 < volume (Function.support f ∩ Ioc 0 1) := by
    refine ((Measure.measure_Ioo_pos volume).mpr hab).trans_le (measure_mono ?_)
    intro y hy
    exact ⟨hf y hy, ha.trans_lt hy.1, (hy.2.trans_le hb).le⟩
  by_cases h : c ≤ 1/2
  · apply positive 0 (1/4) (by norm_num) (by norm_num) (by norm_num)
    intro y hy
    have h' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans (by norm_num)⟩
    change |bump y - c| ≠ 0
    rw [vanishes y h']
    exact (abs_pos.mpr (by linarith [hy.2])).ne'
  · apply positive (3/4) 1 (by norm_num) (by norm_num) (by norm_num)
    intro y hy
    have h' : y ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 3/4).trans hy.1, hy.2⟩
    change |bump y - c| ≠ 0
    rw [vanishes y h']
    exact (abs_pos.mpr (by linarith [hy.1])).ne'

/-- Averaging over a unit interval against a fixed nonconstant output profile
is continuous for every exponent in the statement, and sends a constant
input of zero mean oscillation to a function of positive mean oscillation. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488320.main) := by
  intro h
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let T : (ℝ → ℝ) → ℝ → ℝ := fun f y => (∫ z, f z ∂μ) * bump y
  have operator (p : ℝ) (hp : 1 ≤ p) : LocalOperator p T := by
    have exponent : 1 ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp
    have integrable (f : ℝ → ℝ) (hf : LocalP p f) : Integrable f μ :=
      (hf 0 1).integrable exponent
    refine ⟨?_, ?_, ?_, ?_, 0, 1, 1, zero_le_one, ?_⟩
    · intro f g hf hg
      funext y
      simp [T, integral_add (integrable f hf) (integrable g hg), add_mul]
    · intro r f _
      funext y
      simp [T, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_assoc]
    · intro f g _ _ he
      funext y
      rw [show T f y = (∫ z, f z ∂μ) * bump y from rfl,
        show T g y = (∫ z, g z ∂μ) * bump y from rfl,
        integral_congr_ae (ae_restrict_of_ae he)]
    · intro f _
      refine ⟨continuous_const.mul continuous_bump, ?_⟩
      simpa [T] using (tendsto_const_nhds (x := ∫ z, f z ∂μ)).mul bump_tendsto
    · intro f hf y
      have hb : |bump y| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by linarith [abs_nonneg y])
      simp only [T, abs_mul, one_mul]
      calc
        |∫ z, f z ∂μ| * |bump y| ≤ |∫ z, f z ∂μ| := mul_le_of_le_one_right (abs_nonneg _) hb
        _ ≤ (eLpNorm f 1 μ).toReal := by
          rw [← Real.norm_eq_abs, eLpNorm_one_eq_lintegral_enorm]
          have bound := norm_integral_le_lintegral_norm (μ := μ) f
          simpa only [ofReal_norm] using bound
        _ ≤ (eLpNorm f (ENNReal.ofReal p) μ).toReal :=
          ENNReal.toReal_mono (hf 0 1).2.ne
            (eLpNorm_le_eLpNorm_of_exponent_le exponent (hf 0 1).1)
  let F : ℝ → ℝ → ℝ := fun _ _ => 1
  have hLp : PlaneP 1 F := by
    intro a b c d
    exact memLp_const 1
  have zeroOsc : squareOsc F 0 := by
    intro a b l _
    exact ⟨1, by simp [F]⟩
  obtain ⟨K, _, bounded⟩ := h 1 (by norm_num) T (operator 1 (by norm_num))
  obtain ⟨c, hc⟩ := (bounded F 0 hLp (by norm_num) zeroOsc).2 0 0 1 (by norm_num)
  have hz : (∫ y in (0 : ℝ)..1, |bump y - c|) ≤ 0 := by
    simpa [tensor, T, F] using hc
  exact (not_le_of_gt (positive_oscillation c)) hz
