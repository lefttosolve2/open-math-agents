import OMAStatements.S_mo_262378

/-!
# Hilbert transform below L¹

Proof for the exact Left to Solve statement. The test functions are
normalized smooth bumps supported in [-r, r]. On [2, 3] the principal value
is an ordinary integral, and its negative imaginary part is bounded below
by 1/(4π). The input quasi-norm is at most 2^(1/p) r^(1/p-1).
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA
namespace HilbertSpike

private noncomputable def bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) where
  rIn := r / 2
  rOut := r
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private noncomputable def spike (r : ℝ) (hr : 0 < r) (y : ℝ) : ℂ :=
  ((bump r hr y / r : ℝ) : ℂ)

private theorem spike_smooth (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (spike r hr) := by
  change ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ fun y => bump r hr y / r)
  exact
    Complex.ofRealCLM.contDiff.comp ((bump r hr).contDiff.div_const r)

private theorem spike_compact (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (spike r hr) := by
  exact (bump r hr).hasCompactSupport.comp_left (g := fun x : ℝ => ((x / r : ℝ) : ℂ))
    (by simp)

private theorem bump_eq_zero {r y : ℝ} (hr : 0 < r) (hy : y ∉ Icc (-r) r) :
    bump r hr y = 0 := by
  apply (bump r hr).zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  by_contra! h
  exact hy (abs_le.mp h.le)

private theorem bump_eq_one {r y : ℝ} (hr : 0 < r) (hy : y ∈ Icc (-(r/2)) (r/2)) :
    bump r hr y = 1 := by
  apply (bump r hr).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact abs_le.mpr hy

private theorem hilbert_eq_integral {r x : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hx : x ∈ Icc (2 : ℝ) 3) :
    S_mo_262378.hilbertTransform (spike r hr) x =
      ∫ y, spike r hr y / (Complex.I * Real.pi * (x - y)) := by
  unfold S_mo_262378.hilbertTransform
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 from
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε hε
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hy' : y ∉ Icc (-r) r := by
    intro h
    apply hy
    change ε < |x - y|
    rw [abs_of_pos (by linarith [hx.1, h.2])]
    linarith [hx.1, h.2]
  simp [spike, bump_eq_zero hr hy']

private theorem output_pointwise {r x : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hx : x ∈ Icc (2 : ℝ) 3) :
    1 / (4 * Real.pi) ≤ ‖S_mo_262378.hilbertTransform (spike r hr) x‖ := by
  let μ := volume.restrict (Icc (-r) r)
  let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let g : ℝ → ℂ := fun y => spike r hr y / (Complex.I * Real.pi * (x - y))
  have hcont : ContinuousOn g (Icc (-r) r) := by
    refine (spike_smooth r hr).continuous.continuousOn.div (by fun_prop) ?_
    intro y hy
    have hxy : (0 : ℝ) < x - y := by linarith [hx.1, hy.2]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      (by exact_mod_cast hxy.ne')
  have hg : Integrable g μ := hcont.integrableOn_compact isCompact_Icc
  have hrestrict : (∫ y, g y) = ∫ y, g y ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [g, spike, bump_eq_zero hr hy]
  let k : ℝ := 1 / (4 * Real.pi * r)
  let f : ℝ → ℝ := (Icc (-(r/2)) (r/2)).indicator (fun _ => k)
  have hf : Integrable f μ := by
    exact (integrable_const k).indicator measurableSet_Icc
  have him (y : ℝ) (hy : y ∈ Icc (-r) r) :
      -(g y).im = (bump r hr y / r) / (Real.pi * (x - y)) := by
    have hxy : (0 : ℝ) < x - y := by linarith [hx.1, hy.2]
    dsimp [g, spike]
    rw [show Complex.I * (Real.pi : ℂ) * ((x : ℂ) - y) =
        Complex.I * ((Real.pi * (x - y) : ℝ) : ℂ) by push_cast; ring]
    simp [Complex.div_im, Complex.normSq_apply]
    field_simp [Real.pi_ne_zero, hxy.ne']
  have hmono : ∀ᵐ y ∂μ, f y ≤ -(g y).im := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    rw [him y hy]
    by_cases hsmall : y ∈ Icc (-(r/2)) (r/2)
    · simp only [f, indicator_of_mem hsmall, bump_eq_one hr hsmall]
      have hxy : 0 < x - y := by linarith [hx.1, hy.2]
      have hxy' : x - y ≤ 4 := by linarith [hx.2, hy.1]
      dsimp [k]
      rw [div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_nonneg (show 0 ≤ Real.pi * r by positivity) (sub_nonneg.mpr hxy')]
    · rw [show f y = 0 by simp [f, hsmall]]
      exact div_nonneg (div_nonneg (bump r hr).nonneg hr.le)
        (mul_nonneg Real.pi_pos.le (by linarith [hx.1, hy.2]))
  have hmass : (∫ y, f y ∂μ) = 1 / (4 * Real.pi) := by
    have hsub : Icc (-(r/2)) (r/2) ⊆ Icc (-r) r := by
      intro y hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    dsimp [f]
    rw [integral_indicator measurableSet_Icc]
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub]
    rw [setIntegral_const]
    simp only [measureReal_def, Real.volume_Icc, smul_eq_mul]
    rw [show r / 2 - -(r / 2) = r by ring, ENNReal.toReal_ofReal hr.le]
    dsimp [k]
    field_simp
  rw [hilbert_eq_integral hr hr' hx, hrestrict, ← hmass]
  have hb := integral_mono_ae hf (Complex.imCLM.integrable_comp hg).neg hmono
  change (∫ y, f y ∂μ) ≤ (∫ y, -(g y).im ∂μ) at hb
  have hIm : (∫ y, (g y).im ∂μ) = (∫ y, g y ∂μ).im :=
    Complex.imCLM.integral_comp_comm hg
  rw [integral_neg, hIm] at hb
  exact hb.trans ((neg_le_abs _).trans (Complex.abs_im_le_norm _))

private theorem input_bound {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞}
    (hp : 0 < p) (hp₁ : p < 1) :
    eLpNorm (spike r hr) p volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / p.toReal) * r ^ (1 / p.toReal - 1)) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp₁.ne_top
  let s := Icc (-r) r
  let b : ℝ → ℂ := s.indicator (fun _ => ((1 / r : ℝ) : ℂ))
  have hm : eLpNorm (spike r hr) p volume ≤ eLpNorm b p volume := by
    apply eLpNorm_mono <;> try exact (spike_smooth r hr).continuous.aestronglyMeasurable
    intro y
    by_cases hy : y ∈ s
    · simp only [spike, b, indicator_of_mem hy, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (bump r hr).nonneg hr.le),
        abs_of_nonneg (by positivity : 0 ≤ 1 / r)]
      exact div_le_div_of_nonneg_right (bump r hr).le_one hr.le
    · simp [b, s, hy, spike, bump_eq_zero hr hy]
  refine hm.trans_eq ?_
  rw [show b = s.indicator (fun _ : ℝ => ((1 / r : ℝ) : ℂ)) by rfl,
    eLpNorm_indicator_const (s := s) (by first | exact measurableSet_Icc | exact measurableSet_Icc.nullMeasurableSet) hp.ne' hp₁.ne_top]
  simp only [s, Real.volume_Icc, sub_neg_eq_add, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / r)]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ r+r) (by positivity),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / r)]
  congr 1
  rw [show r + r = 2 * r by ring, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
    Real.rpow_sub hr, Real.rpow_one]
  ring

private theorem output_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1) {q : ℝ≥0∞}
    (hq : 0 < q) (hq₁ : q < 1) :
    ENNReal.ofReal (1 / (4 * Real.pi)) ≤
      eLpNorm (S_mo_262378.hilbertTransform (spike r hr)) q volume := by
  let b := (Icc (2 : ℝ) 3).indicator (fun _ => ((1 / (4 * Real.pi) : ℝ) : ℂ))
  calc
    _ = eLpNorm b q volume := by
      dsimp [b]
      rw [eLpNorm_indicator_const (s := Icc (2 : ℝ) 3)
        (by first | exact measurableSet_Icc | exact measurableSet_Icc.nullMeasurableSet) hq.ne'
        hq₁.ne_top]
      norm_num [Real.volume_Icc, ← ofReal_norm,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (4 * Real.pi))]
    _ ≤ _ := by
      apply eLpNorm_mono <;> try exact (show Measurable b from
        measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
      intro x
      by_cases hx : x ∈ Icc (2 : ℝ) 3
      · simpa [b, hx, abs_of_nonneg (by positivity : 0 ≤ 1 / (4 * Real.pi))]
          using output_pointwise hr hr' hx
      · simp [b, hx]

end HilbertSpike

private theorem hilbert_spike_solution :
    type_of% @OMA.S_mo_262378.main := by
  rintro ⟨p, q, C, hp, hp₁, hq, hq₁, hC, hbound⟩
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp₁.ne_top
  have hpR₁ : p.toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hp₁
  have hexp : 0 < 1 / p.toReal - 1 := sub_pos.mpr ((lt_div_iff₀ hpR).mpr (by simpa))
  let A : ℝ := C.toReal * (2 : ℝ) ^ (1 / p.toReal)
  let d : ℝ := 1 / (4 * Real.pi)
  have hd : 0 < d := by dsimp [d]; positivity
  have hlim : Tendsto (fun r : ℝ => A * r ^ (1 / p.toReal - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => r ^ (1 / p.toReal - 1)) 0 := by
      exact Real.continuousAt_rpow_const _ _ (Or.inr hexp.le)
    have hzero : (0 : ℝ) ^ (1 / p.toReal - 1) = 0 := Real.zero_rpow hexp.ne'
    simpa only [hzero, mul_zero] using
      (tendsto_const_nhds.mul (hc.tendsto.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun r : ℝ => A * r ^ (1 / p.toReal - 1)) (𝓝[>] 0)
          (𝓝 (A * (0 : ℝ) ^ (1 / p.toReal - 1))))
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ A * r ^ (1 / p.toReal - 1) < d := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hlim.eventually (gt_mem_nhds hd)] with r h₀ h₁ h₂
    exact ⟨h₀, h₁, h₂⟩
  obtain ⟨r, hr, hr', hsmall⟩ := hevent.exists
  have h := (HilbertSpike.output_bound hr hr' hq hq₁).trans
    ((hbound _ (HilbertSpike.spike_smooth r hr) (HilbertSpike.spike_compact r hr)).trans
      (mul_le_mul' (le_refl C) (HilbertSpike.input_bound hr hp hp₁)))
  change ENNReal.ofReal d ≤ C * _ at h
  rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  have hpos : 0 ≤ A * r ^ (1 / p.toReal - 1) := by dsimp [A]; positivity
  exact (not_le_of_gt hsmall) ((ENNReal.ofReal_le_ofReal_iff hpos).mp
    (by simpa [A, mul_assoc] using h))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_262378.main :=
  OMA.hilbert_spike_solution
