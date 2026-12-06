import OMAStatements.S_mo_194664

open Set Filter MeasureTheory
open scoped Topology Laplacian ContDiff SchwartzMap ENNReal

namespace OMA.S_mo_194664

noncomputable def rationalBit (s : ℝ) : ℝ := by
  classical
  exact if Irrational s then 0 else 1

noncomputable def fourValue (s r : ℝ) : ℝ := 1 + rationalBit s + 2 * rationalBit r

theorem fourValue_elliptic (s r : ℝ) : 1 ≤ fourValue s r ∧ fourValue s r ≤ 4 := by
  unfold fourValue rationalBit
  split <;> split <;> norm_num

private theorem fourValue_eq_cases {s r t q : ℝ} (h : fourValue s r = fourValue t q) :
    (Irrational s ↔ Irrational t) ∧ (Irrational r ↔ Irrational q) := by
  by_cases hs : Irrational s <;> by_cases hr : Irrational r <;>
    by_cases ht : Irrational t <;> by_cases hq : Irrational q <;>
    (simp_all [fourValue, rationalBit] <;> linarith)

private theorem const_of_range_fourValue {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsPreconnected A) {f : X → ℝ}
    (hf : ContinuousOn f A) (hrange : ∀ x ∈ A, ∃ s r, f x = fourValue s r)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) : f x = f y := by
  have hfinite : ∀ x ∈ A, f x = 1 ∨ f x = 2 ∨ f x = 3 ∨ f x = 4 := by
    intro z hz
    obtain ⟨s, r, h⟩ := hrange z hz
    rw [h]
    unfold fourValue rationalBit
    split <;> split <;> norm_num
  have hlo : ∀ {u v}, u ∈ A → v ∈ A → f u < f v → False := by
    intro u v hu hv huv
    have gap : f u + 1 ≤ f v := by
      rcases hfinite u hu with h | h | h | h <;>
        rcases hfinite v hv with k | k | k | k <;> linarith
    have hbetween : f u + 1 / 2 ∈ Icc (f u) (f v) := by
      constructor <;> linarith
    have hp := (hA.image f hf).ordConnected
    obtain ⟨w, hw, hfw⟩ := hp.out (mem_image_of_mem f hu) (mem_image_of_mem f hv) hbetween
    rcases hfinite u hu with h | h | h | h <;>
      rcases hfinite w hw with k | k | k | k <;> linarith
  exact le_antisymm (le_of_not_gt (hlo hy hx)) (le_of_not_gt (hlo hx hy))

private theorem const_of_irrationality {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsPreconnected A) {f : X → ℝ}
    (hf : ContinuousOn f A) (hbit : ∀ x y, x ∈ A → y ∈ A →
      (Irrational (f x) ↔ Irrational (f y)))
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) : f x = f y := by
  have hcontra : ∀ {u v}, u ∈ A → v ∈ A → f u < f v → False := by
    intro u v hu hv huv
    have hp := (hA.image f hf).ordConnected
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn huv
    obtain ⟨r, hr, hr₁, hr₂⟩ := exists_irrational_btwn huv
    obtain ⟨q', hq', hqval⟩ := hp.out (mem_image_of_mem f hu) (mem_image_of_mem f hv)
      (show (q : ℝ) ∈ Icc (f u) (f v) from ⟨hq₁.le, hq₂.le⟩)
    obtain ⟨r', hr', hrval⟩ := hp.out (mem_image_of_mem f hu) (mem_image_of_mem f hv)
      (show r ∈ Icc (f u) (f v) from ⟨hr₁.le, hr₂.le⟩)
    have hsame := hbit q' r' hq' hr'
    rw [hqval, hrval] at hsame
    exact (Rat.not_irrational q) (hsame.mpr hr)
  exact le_antisymm (le_of_not_gt (hcontra hy hx)) (le_of_not_gt (hcontra hx hy))

theorem local_strain_constant
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s r laplacian momentum : X → ℝ) {x : X} (hnonzero : laplacian x ≠ 0)
    (hs : Continuous s) (hr : Continuous r) (hlap : Continuous laplacian)
    (hmomentum : Continuous momentum)
    (heq : ∀ y, momentum y = fourValue (s y) (r y) * laplacian y) :
    (s =ᶠ[𝓝 x] fun _ => s x) ∧ (r =ᶠ[𝓝 x] fun _ => r x) := by
  have hset : {y | laplacian y ≠ 0} ∈ 𝓝 x :=
    (isOpen_ne_fun hlap continuous_const).mem_nhds hnonzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hset
  have hne : ∀ y ∈ Metric.ball x ε, laplacian y ≠ 0 := fun _ hy => hball hy
  have hquot : ∀ y ∈ Metric.ball x ε, momentum y / laplacian y = fourValue (s y) (r y) := by
    intro y hy
    exact (div_eq_iff (hne y hy)).mpr (heq y)
  have hbit : ∀ y z, y ∈ Metric.ball x ε → z ∈ Metric.ball x ε →
      (Irrational (s y) ↔ Irrational (s z)) ∧ (Irrational (r y) ↔ Irrational (r z)) := by
    intro y z hy hz
    have hsame := const_of_range_fourValue Metric.isPreconnected_ball
      (hmomentum.continuousOn.div hlap.continuousOn hne) (fun w hw => ⟨s w, r w, hquot w hw⟩)
      hy hz
    change momentum y / laplacian y = momentum z / laplacian z at hsame
    rw [hquot y hy, hquot z hz] at hsame
    exact fourValue_eq_cases hsame
  constructor <;> apply Filter.eventually_of_mem (Metric.ball_mem_nhds x hε) <;>
    intro y hy
  · exact const_of_irrationality Metric.isPreconnected_ball hs.continuousOn
      (fun y z hy hz => (hbit y z hy hz).1) hy (Metric.mem_ball_self hε)
  · exact const_of_irrationality Metric.isPreconnected_ball hr.continuousOn
      (fun y z hy hz => (hbit y z hy hz).2) hy (Metric.mem_ball_self hε)

private theorem axisD_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (v : ℂ) :
    ContDiff ℝ 1 (axisD v f) := by
  exact (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const

private theorem axisD_axisD {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x v w : ℂ) :
    axisD v (axisD w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  unfold axisD
  rw [fderiv_clm_apply
    ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable_one x)
    (differentiableAt_const w)]
  simp

private theorem axisD_comm {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x v w : ℂ) :
    axisD v (axisD w f) x = axisD w (axisD v f) x := by
  rw [axisD_axisD hf, axisD_axisD hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq v w

theorem laplacian_axes {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℂ) :
    Δ f x = axisD 1 (axisD 1 f) x + axisD Complex.I (axisD Complex.I f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply, axisD_axisD hf]

private theorem axisD_strain12 {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x w : ℂ) : 2 * axisD w (strain12 u v) x =
      axisD w (axisD Complex.I u) x + axisD w (axisD 1 v) x := by
  have hu' := (axisD_smooth hu Complex.I).differentiable_one x
  have hv' := (axisD_smooth hv 1).differentiable_one x
  change 2 * (fderiv ℝ (fun y => (1 / 2 : ℝ) * (axisD Complex.I u + axisD 1 v) y) x) w =
    (fderiv ℝ (axisD Complex.I u) x) w + (fderiv ℝ (axisD 1 v) x) w
  rw [fderiv_const_mul (hu'.add hv'), fderiv_add hu' hv']
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring

/-- For an incompressible plane field, `Δu` equals twice the first component of `div S`. -/
theorem laplacian_first_of_div_zero {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hdiv : ∀ x, axisD 1 u x + axisD Complex.I v x = 0) (x : ℂ) :
    Δ u x = 2 * (axisD 1 (axisD 1 u) x + axisD Complex.I (strain12 u v) x) := by
  have heq : (fun y => axisD 1 u y + axisD Complex.I v y) = fun _ => 0 := funext hdiv
  have hzero : axisD 1 (axisD 1 u) x + axisD 1 (axisD Complex.I v) x = 0 := by
    have hz := congrArg (fun f : ℂ → ℝ => fderiv ℝ f x (1 : ℂ)) heq
    change (fderiv ℝ (axisD 1 u + axisD Complex.I v) x) 1 = _ at hz
    rw [fderiv_add ((axisD_smooth hu 1).differentiable_one x)
      ((axisD_smooth hv Complex.I).differentiable_one x)] at hz
    simpa [axisD] using hz
  rw [laplacian_axes hu]
  have hs := axisD_strain12 hu hv x Complex.I
  rw [axisD_comm hv x Complex.I 1] at hs
  linarith

theorem fourValue_forces_first_harmonic {u v momentum : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hmomentum : Continuous momentum)
    (hdiv : ∀ x, axisD 1 u x + axisD Complex.I v x = 0)
    (hequation : ∀ x, momentum x = fourValue (axisD 1 u x) (strain12 u v x) * Δ u x) :
    Δ u = 0 := by
  funext x
  by_contra hx
  change Δ u x ≠ 0 at hx
  have h11 := (axisD_smooth hu 1).continuous
  have h12 : Continuous (strain12 u v) := continuous_const.mul
    ((axisD_smooth hu Complex.I).continuous.add (axisD_smooth hv 1).continuous)
  have hlap : Continuous (Δ u) := by
    rw [show Δ u = fun y => _ from funext (laplacian_axes hu)]
    exact (((axisD_smooth hu 1).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      (((axisD_smooth hu Complex.I).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨hs, hr⟩ := local_strain_constant _ _ _ _ hx h11 h12 hlap hmomentum hequation
  have hs0 : axisD 1 (axisD 1 u) x = 0 := by simp [axisD, hs.fderiv_eq]
  have hr0 : axisD Complex.I (strain12 u v) x = 0 := by simp [axisD, hr.fderiv_eq]
  exact hx (by rw [laplacian_first_of_div_zero hu hv hdiv, hs0, hr0]; ring)

private theorem axisD_compact {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (axisD v f) := hf.fderiv_apply ℝ v

private theorem twice_by_parts {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hg₀ : HasCompactSupport g) (v : ℂ) :
    (∫ x, f x * axisD v (axisD v g) x) = ∫ x, axisD v (axisD v f) x * g x := by
  have hcf := (axisD_smooth hf v).continuous
  have hcg := (axisD_smooth hg v).continuous
  have hg₁ := axisD_compact hg₀ v
  have hg₂ := axisD_compact hg₁ v
  have hcff : Continuous (axisD v (axisD v f)) :=
    ((axisD_smooth hf v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcgg : Continuous (axisD v (axisD v g)) :=
    ((axisD_smooth hg v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ : (∫ x, f x * axisD v (axisD v g) x) = -∫ x, axisD v f x * axisD v g x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hcf.mul hcg).integrable_of_hasCompactSupport hg₁.mul_left)
      ((hf.continuous.mul hcgg).integrable_of_hasCompactSupport hg₂.mul_left)
      ((hf.continuous.mul hcg).integrable_of_hasCompactSupport hg₁.mul_left)
      (fun x _ => hf.differentiable (by norm_num) x)
      (fun x _ => (axisD_smooth hg v).differentiable_one x)
  have h₂ : (∫ x, axisD v f x * axisD v g x) = -∫ x, axisD v (axisD v f) x * g x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hcff.mul hg.continuous).integrable_of_hasCompactSupport hg₀.mul_left)
      ((hcf.mul hcg).integrable_of_hasCompactSupport hg₁.mul_left)
      ((hcf.mul hg.continuous).integrable_of_hasCompactSupport hg₀.mul_left)
      (fun x _ => (axisD_smooth hf v).differentiable_one x)
      (fun x _ => hg.differentiable (by norm_num) x)
  rw [h₁, h₂, neg_neg]

theorem harmonic_test_integral {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hg₀ : HasCompactSupport g) : (∫ x, f x * Δ g x) = ∫ x, Δ f x * g x := by
  simp_rw [laplacian_axes hf, laplacian_axes hg, mul_add, add_mul]
  have hc₂ {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w) (v : ℂ) :
      Continuous (axisD v (axisD v w)) :=
    ((axisD_smooth hw v).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfg (v : ℂ) : Integrable (fun x => f x * axisD v (axisD v g) x) :=
    (hf.continuous.mul (hc₂ hg v)).integrable_of_hasCompactSupport
      (axisD_compact (axisD_compact hg₀ v) v).mul_left
  have hgf (v : ℂ) : Integrable (fun x => axisD v (axisD v f) x * g x) :=
    ((hc₂ hf v).mul hg.continuous).integrable_of_hasCompactSupport hg₀.mul_left
  rw [integral_add (hfg 1) (hfg Complex.I), integral_add (hgf 1) (hgf Complex.I),
    twice_by_parts hf hg hg₀, twice_by_parts hf hg hg₀]

theorem bessel4_representative_iff (f : ℂ → ℝ) :
    (∃ b, Bessel4Representative f b) ↔
      ∃ raw : PlaneL2, (⇑raw =ᵐ[volume] fun x => (f x : ℂ)) ∧
        TemperedDistribution.MemSobolev 4 2 (raw : 𝓢'(ℂ, ℂ)) := by
  constructor
  · rintro ⟨b, raw, he, hb⟩
    exact ⟨raw, he, b, hb⟩
  · rintro ⟨raw, he, b, hb⟩
    exact ⟨b, raw, he, hb⟩

private theorem bessel_test_continuous (φ : 𝓢(ℂ, ℂ)) :
    Continuous (fun q : PlaneL2 =>
      (TemperedDistribution.besselPotential ℂ ℂ (-4) (q : 𝓢'(ℂ, ℂ))) φ) := by
  let e : PlaneL2 →L[ℂ] 𝓢'(ℂ, ℂ) := MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2
  let B : 𝓢'(ℂ, ℂ) →L[ℂ] 𝓢'(ℂ, ℂ) := TemperedDistribution.besselPotential ℂ ℂ (-4)
  let ev : 𝓢'(ℂ, ℂ) →L[ℂ] ℂ := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ
  change Continuous (fun q : PlaneL2 => ev (B (e q)))
  exact ev.continuous.comp (B.continuous.comp e.continuous)

private theorem bessel_test_equality {f g : ℂ → ℝ} {b : PlaneL2}
    (hf : Bessel4Representative f b) (φ : 𝓢(ℂ, ℂ)) (hφ : ∀ x, φ x = (g x : ℂ)) :
    (TemperedDistribution.besselPotential ℂ ℂ (-4) (b : 𝓢'(ℂ, ℂ))) φ =
      Complex.ofReal (∫ x, f x * g x) := by
  obtain ⟨raw, hraw, hb⟩ := hf
  rw [← hb, TemperedDistribution.besselPotential_besselPotential_apply]
  have hb₀ : (4 : ℝ) + (-4) = 0 := by norm_num
  rw [hb₀, TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x, Complex.ofReal (f x * g x) := by
      apply integral_congr_ae
      filter_upwards [hraw] with x hx
      rw [hx, hφ, Complex.ofReal_mul, smul_eq_mul, mul_comm]
    _ = _ := integral_complex_ofReal

private theorem test_integral_continuous {u : ℝ → ℂ → ℝ} {J : Set ℝ}
    (hu : Sobolev4ContinuousOn u J) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hg₀ : HasCompactSupport g) :
    ContinuousOn (fun t => ∫ x, u t x * g x) J := by
  obtain ⟨b, hb, hu⟩ := hu
  let φ : 𝓢(ℂ, ℂ) :=
    (hg₀.comp_left (by simp : Complex.ofRealCLM 0 = 0)).toSchwartzMap
      (hg.continuousLinearMap_comp Complex.ofRealCLM)
  apply (Complex.continuous_re.comp_continuousOn' ((bessel_test_continuous φ).comp_continuousOn' hb)).congr
  intro t ht
  change (∫ x, u t x * g x) =
    ((TemperedDistribution.besselPotential ℂ ℂ (-4) (b t : 𝓢'(ℂ, ℂ))) φ).re
  rw [bessel_test_equality (g := g) (hu t ht) φ (fun _ => rfl), Complex.ofReal_re]

private theorem axisD_smooth_top {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ContDiff ℝ ∞ (axisD v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem two_le_smooth : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by
  change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
  exact WithTop.coe_le_coe.mpr le_top

private theorem laplacian_smooth_compact {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : ContDiff ℝ ∞ (Δ f) ∧ HasCompactSupport (Δ f) := by
  rw [show Δ f = fun x => _ from funext (laplacian_axes (hf.of_le two_le_smooth))]
  exact ⟨(axisD_smooth_top (axisD_smooth_top hf 1) 1).add
      (axisD_smooth_top (axisD_smooth_top hf Complex.I) Complex.I),
    (axisD_compact (axisD_compact hfc 1) 1).add
      (axisD_compact (axisD_compact hfc Complex.I) Complex.I)⟩

theorem harmonic_initial_trace {u : ℝ → ℂ → ℝ} {T : ℝ} (hT : 0 < T)
    (hS : Sobolev4ContinuousOn u (Icc 0 T))
    (hu₀ : ContDiff ℝ 2 (u 0)) (hu : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t))
    (hΔ : ∀ t ∈ Ioo 0 T, Δ (u t) = 0) :
    Δ (u 0) = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hΔc : Continuous (Δ (u 0)) := by
    rw [show Δ (u 0) = fun x => _ from funext (laplacian_axes hu₀)]
    exact (((axisD_smooth hu₀ 1).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      (((axisD_smooth hu₀ Complex.I).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  apply Measure.eq_of_ae_eq (μ := volume) _ hΔc continuous_const
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hΔc.locallyIntegrable (μ := volume))
  intro g hg hgc
  have hg₂ : ContDiff ℝ 2 g := hg.of_le two_le_smooth
  have hcont := test_integral_continuous hS (laplacian_smooth_compact hg hgc).1
    (laplacian_smooth_compact hg hgc).2
  have heq : EqOn (fun t => ∫ x, u t x * Δ g x) (fun _ => (0 : ℝ)) (Ioo 0 T) := by
    intro t ht
    change (∫ x, u t x * Δ g x) = 0
    rw [harmonic_test_integral (hu t ht) hg₂ hgc, hΔ t ht]
    simp
  have hlim := heq.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne])
  have htest := hlim h0
  simpa [smul_eq_mul, mul_comm] using (harmonic_test_integral hu₀ hg₂ hgc).symm.trans htest

noncomputable def cutoff : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def stream (x : ℂ) : ℝ := cutoff x * x.im

noncomputable def initialU : ℂ → ℝ := axisD Complex.I stream
noncomputable def initialV : ℂ → ℝ := -axisD 1 stream

theorem stream_smooth : ContDiff ℝ ∞ stream :=
  cutoff.contDiff.mul Complex.imCLM.contDiff

theorem stream_compact : HasCompactSupport stream := cutoff.hasCompactSupport.mul_right

theorem initialU_smooth : ContDiff ℝ ∞ initialU := axisD_smooth_top stream_smooth Complex.I
theorem initialV_smooth : ContDiff ℝ ∞ initialV := (axisD_smooth_top stream_smooth 1).neg
theorem initialU_compact : HasCompactSupport initialU := axisD_compact stream_compact Complex.I
theorem initialV_compact : HasCompactSupport initialV := (axisD_compact stream_compact 1).neg

theorem compact_smooth_memSobolev4 {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ b, Bessel4Representative f b := by
  let σ : 𝓢(ℂ, ℂ) := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (hf.continuousLinearMap_comp Complex.ofRealCLM)
  obtain ⟨b, hb⟩ := σ.memSobolev (s := 4) (p := 2)
  refine ⟨b, σ.toLp 2, σ.coeFn_toLp 2 volume, ?_⟩
  simpa [MeasureTheory.Lp.toTemperedDistribution_toLp_eq] using hb

theorem initial_div_free (x : ℂ) : axisD 1 initialU x + axisD Complex.I initialV x = 0 := by
  have h₂ : ContDiff ℝ 2 stream := stream_smooth.of_le two_le_smooth
  have hneg : axisD Complex.I initialV x = -axisD Complex.I (axisD 1 stream) x := by
    simp [initialV, axisD, fderiv_neg]
  rw [hneg, initialU, axisD_comm h₂ x 1 Complex.I]
  exact add_neg_cancel _

theorem initialU_not_harmonic : Δ initialU ≠ 0 := by
  have h0 : stream =ᶠ[𝓝 (0 : ℂ)] Complex.imCLM := by
    filter_upwards [cutoff.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self (by
      norm_num [cutoff]))] with x hx
    change cutoff x = 1 at hx
    simp [stream, hx]
  have hu0 : initialU 0 = 1 := by
    unfold initialU axisD
    rw [h0.fderiv_eq, Complex.imCLM.fderiv]
    simp
  have h3 : stream =ᶠ[𝓝 (3 : ℂ)] (fun _ => 0) := by
    have hopen : IsOpen {x : ℂ | cutoff.rOut < dist x 0} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hmem : (3 : ℂ) ∈ {x : ℂ | cutoff.rOut < dist x 0} := by
      change (2 : ℝ) < dist (3 : ℂ) 0
      norm_num [dist_zero_right, Complex.norm_ofNat]
    filter_upwards [hopen.mem_nhds hmem] with x hx
    have hx' : cutoff.rOut ≤ dist x 0 := le_of_lt hx
    simp [stream, cutoff.zero_of_le_dist hx']
  have hu3 : initialU 3 = 0 := by simp [initialU, axisD, h3.fderiv_eq]
  intro hh
  have hH : InnerProductSpace.HarmonicOnNhd initialU univ := fun x _ =>
    ⟨(initialU_smooth.of_le two_le_smooth).contDiffAt, hh.eventuallyEq⟩
  have he := InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant initialU hH
    (initialU_compact.isCompact_range initialU_smooth.continuous).isBounded 0 3
  rw [hu0, hu3] at he
  norm_num at he

theorem tensor_quadratic_form (μ : ℝ → ℝ → ℝ) (s r : ℝ) (ξ η : Fin 2 → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, viscosityTensor μ s r i j k l * ξ k * ξ l * η i * η j) =
      μ s r * ((ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2)) := by
  simp [Fin.sum_univ_two, viscosityTensor]
  ring

theorem tensor_action (μ : ℝ → ℝ → ℝ) (s r : ℝ) (f : Fin 2 → ℂ → ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (i : Fin 2) (x : ℂ) :
    (∑ j, ∑ k, ∑ l, viscosityTensor μ s r i j k l *
      axisD (![1, Complex.I] k) (axisD (![1, Complex.I] l) (f j)) x) = μ s r * Δ (f i) x := by
  rw [laplacian_axes (hf i)]
  fin_cases i <;> simp [Fin.sum_univ_two, viscosityTensor] <;> ring

theorem no_classical_solution (T : ℝ) (hT : 0 < T) (u v p : ℝ → ℂ → ℝ) :
    ¬ ClassicalSolution fourValue T initialU initialV u v p := by
  intro H
  have hΔ : ∀ t ∈ Ioo 0 T, Δ (u t) = 0 := by
    intro t ht
    have hu := H.spatialU t ht
    have hv := H.spatialV t ht
    have hp := H.spatialP t ht
    have hm : Continuous (fun x => materialDerivative u v u t x + axisD 1 (p t) x) :=
      (((H.timeU t ht).add (hu.continuous.mul (axisD_smooth hu 1).continuous)).add
        (hv.continuous.mul (axisD_smooth hu Complex.I).continuous)).add
        ((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact fourValue_forces_first_harmonic hu hv hm (H.divergence t ht) (H.momentumU t ht)
  have hu0 : ContDiff ℝ 2 (u 0) := by
    rw [H.traceU]
    exact initialU_smooth.of_le two_le_smooth
  have hc := harmonic_initial_trace hT H.sobolevU hu0 H.spatialU hΔ
  rw [H.traceU] at hc
  exact initialU_not_harmonic hc

theorem counterexample :
    ∃ (μ : ℝ → ℝ → ℝ) (f₀ g₀ : ℂ → ℝ),
      (∀ s r, 1 ≤ μ s r ∧ μ s r ≤ 4) ∧
      (∀ s r (ξ η : Fin 2 → ℝ),
        (ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2) ≤
          ∑ i, ∑ j, ∑ k, ∑ l, viscosityTensor μ s r i j k l * ξ k * ξ l * η i * η j) ∧
      ContDiff ℝ ∞ f₀ ∧ ContDiff ℝ ∞ g₀ ∧ HasCompactSupport f₀ ∧ HasCompactSupport g₀ ∧
      (∃ b, Bessel4Representative f₀ b) ∧ (∃ b, Bessel4Representative g₀ b) ∧
      (∀ x, axisD 1 f₀ x + axisD Complex.I g₀ x = 0) ∧
      (∀ T > 0, ∀ u v p, ¬ ClassicalSolution μ T f₀ g₀ u v p) := by
  refine ⟨fourValue, initialU, initialV, fourValue_elliptic, ?_, initialU_smooth, initialV_smooth,
    initialU_compact, initialV_compact, compact_smooth_memSobolev4 initialU_smooth initialU_compact,
    compact_smooth_memSobolev4 initialV_smooth initialV_compact, initial_div_free,
    no_classical_solution⟩
  intro s r ξ η
  rw [tensor_quadratic_form]
  simpa using mul_le_mul_of_nonneg_right (fourValue_elliptic s r).1
    (show 0 ≤ (ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2) by positivity)

end OMA.S_mo_194664

theorem OMA.solution : type_of% @OMA.S_mo_194664.main :=
  OMA.S_mo_194664.counterexample
