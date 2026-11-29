-- Port: openai/math lean/OAI/Analysis/CircleDomains/LengthArea.lean (Apache-2.0, Copyright OpenAI),
-- conditional rigidity from length and area estimates; the area bounds and the flux limit are new.
import OMAReductions.R_arxiv_2409_19103_R1_H1_R1_H1_R1

noncomputable section

namespace LengthAreaPort

open Set Function Metric Bornology Filter MeasureTheory
open scoped Topology

namespace LengthArea

theorem summable_mul_of_squares {ι : Type*} {r s : ι → ℝ}
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2)) :
    Summable (fun j ↦ r j * s j) := by
  apply (hr.add hs).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|r j| - |s j|), sq_abs (r j), sq_abs (s j),
    sq_nonneg (r j), sq_nonneg (s j)]

theorem hasSum_square_discrepancy {ι : Type*} {r s : ι → ℝ}
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2)) :
    HasSum (fun j ↦ (r j - s j) ^ 2)
      ((∑' j, r j ^ 2) - 2 * (∑' j, r j * s j) + (∑' j, s j ^ 2)) := by
  have hp := summable_mul_of_squares hr hs
  convert! (hr.hasSum.sub (hp.hasSum.mul_left 2)).add hs.hasSum using 1
  ext j
  ring

theorem discrepancy_nonpos {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} {r s : ι → ℝ} {A : ℝ}
    (hu : Integrable u μ) (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2))
    (hsource : (∫ _, (1 : ℝ) ∂μ) + Real.pi * (∑' j, r j ^ 2) ≤ A)
    (htarget : (∫ x, u x ^ 2 ∂μ) + Real.pi * (∑' j, s j ^ 2) ≤ A)
    (hflux : 2 * A ≤ 2 * (∫ x, u x ∂μ) + 2 * Real.pi * (∑' j, r j * s j)) :
    (∫ x, (u x - 1) ^ 2 ∂μ) + Real.pi * (∑' j, (r j - s j) ^ 2) ≤ 0 := by
  have hpoly : (fun x ↦ (u x - 1) ^ 2) =
      (fun x ↦ (u x ^ 2 - 2 * u x) + 1) := by
    funext x
    ring
  have hsub : Integrable (fun x ↦ u x ^ 2 - 2 * u x) μ := hu2.sub (hu.const_mul 2)
  rw [hpoly, integral_add hsub (integrable_const 1),
    integral_sub hu2 (hu.const_mul 2), integral_const_mul,
    (hasSum_square_discrepancy hr hs).tsum_eq]
  nlinarith

theorem equality_of_estimates {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} {r s : ι → ℝ} {A : ℝ}
    (hu : Integrable u μ) (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2))
    (hsource : (∫ _, (1 : ℝ) ∂μ) + Real.pi * (∑' j, r j ^ 2) ≤ A)
    (htarget : (∫ x, u x ^ 2 ∂μ) + Real.pi * (∑' j, s j ^ 2) ≤ A)
    (hflux : 2 * A ≤ 2 * (∫ x, u x ∂μ) + 2 * Real.pi * (∑' j, r j * s j)) :
    (u =ᵐ[μ] fun _ ↦ 1) ∧ (∀ j, r j = s j) := by
  have hd := discrepancy_nonpos hu hu2 hr hs hsource htarget hflux
  have hi : 0 ≤ ∫ x, (u x - 1) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have ht : 0 ≤ ∑' j, (r j - s j) ^ 2 := tsum_nonneg fun j ↦ sq_nonneg _
  have hp : 0 ≤ Real.pi * (∑' j, (r j - s j) ^ 2) := mul_nonneg Real.pi_pos.le ht
  have hiz : (∫ x, (u x - 1) ^ 2 ∂μ) = 0 := by linarith
  have htz : (∑' j, (r j - s j) ^ 2) = 0 := by nlinarith [Real.pi_pos]
  have hint : Integrable (fun x ↦ (u x - 1) ^ 2) μ := by
    convert! (hu2.sub (hu.const_mul 2)).add (integrable_const 1) using 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  constructor
  · have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (u x - 1)) hint).mp hiz
    filter_upwards [hae] with x hx
    have h : u x - 1 = 0 := sq_eq_zero_iff.mp hx
    linarith
  · intro j
    have hle := (hasSum_square_discrepancy hr hs).summable.le_tsum j
      (fun k _ ↦ sq_nonneg (r k - s k))
    rw [htz] at hle
    nlinarith [sq_nonneg (r j - s j)]

theorem norm_deriv_eq_one_of_ae {f : ℂ → ℂ} {D W : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hW : IsOpen W) (hWD : W ⊆ D)
    (hae : (fun z ↦ ‖deriv f z‖) =ᵐ[volume.restrict W] fun _ ↦ 1) :
    ∀ z ∈ W, ‖deriv f z‖ = 1 :=
  Measure.eqOn_open_of_ae_eq hae hW ((hf.deriv hD).continuousOn.norm.mono hWD) continuousOn_const

theorem affine_of_unit_derivative_on_open {f : ℂ → ℂ} {D W : Set ℂ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hW : IsOpen W) (hne : W.Nonempty) (hWD : W ⊆ D)
    (hnorm : ∀ z ∈ W, ‖deriv f z‖ = 1) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ D, f z = a * z + b := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hd : DifferentiableOn ℂ (deriv f) D := hf.deriv hD
  have hevent : (deriv f) =ᶠ[𝓝 z₀] fun _ ↦ deriv f z₀ := by
    apply Complex.eventually_eq_of_isLocalMax_norm
    · exact hd.eventually_differentiableAt (hD.mem_nhds (hWD hz₀))
    · filter_upwards [hW.mem_nhds hz₀] with z hz
      change ‖deriv f z‖ ≤ ‖deriv f z₀‖
      rw [hnorm z hz, hnorm z₀ hz₀]
  have heq : EqOn (deriv f) (fun _ ↦ deriv f z₀) D :=
    (hd.analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      hc (hWD hz₀) hevent
  have hlin : Differentiable ℂ (fun z : ℂ ↦ deriv f z₀ * z) :=
    differentiable_id.const_mul _
  have heq' : EqOn (deriv f) (deriv (fun z : ℂ ↦ deriv f z₀ * z)) D := by
    intro z hz
    simpa using heq hz
  obtain ⟨b, hb⟩ := hD.exists_eq_add_of_deriv_eq hc hf hlin.differentiableOn heq'
  exact ⟨deriv f z₀, b, hnorm z₀ hz₀, hb⟩

theorem affine_coefficients_of_principal_normalization {a b : ℂ}
    (hlim : Tendsto (fun z : ℂ ↦ a * z + b - z) (cobounded ℂ) (𝓝 0)) :
    a = 1 ∧ b = 0 := by
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hprod : Tendsto (fun z : ℂ ↦ (a * z + b - z) * z⁻¹)
      (cobounded ℂ) (𝓝 0) := by simpa using hlim.mul hinv
  have hne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := isBounded_singleton
  have heq : (fun z : ℂ ↦ (a * z + b - z) * z⁻¹) =ᶠ[cobounded ℂ]
      (fun z ↦ (a - 1) + b * z⁻¹) := by
    filter_upwards [hne] with z hz
    simp only [sub_mul, add_mul, mul_assoc, mul_inv_cancel₀ hz, mul_one]
    ring
  have ha_lim : Tendsto (fun z : ℂ ↦ (a - 1) + b * z⁻¹)
      (cobounded ℂ) (𝓝 (a - 1)) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul b)
  have ha : a = 1 := sub_eq_zero.mp (tendsto_nhds_unique ha_lim (hprod.congr' heq))
  refine ⟨ha, ?_⟩
  have hb_lim : Tendsto (fun _ : ℂ ↦ b) (cobounded ℂ) (𝓝 0) := by
    simpa [ha] using hlim
  exact tendsto_nhds_unique tendsto_const_nhds hb_lim

theorem eq_id_of_affine_and_principal_normalization {f : ℂ → ℂ}
    {D : Set ℂ} {a b : ℂ} (hD : IsBounded Dᶜ)
    (haffine : ∀ z ∈ D, f z = a * z + b)
    (hlim : Tendsto (fun z : ℂ ↦ f z - z) (cobounded ℂ) (𝓝 0)) :
    ∀ z ∈ D, f z = z := by
  have hmem : ∀ᶠ z : ℂ in cobounded ℂ, z ∈ D := by
    simpa only [eventually_mem_set, isBounded_def, compl_compl] using hD
  have he : (fun z : ℂ ↦ f z - z) =ᶠ[cobounded ℂ] (fun z ↦ a * z + b - z) := by
    filter_upwards [hmem] with z hz
    rw [haffine z hz]
  obtain ⟨ha, hb⟩ := affine_coefficients_of_principal_normalization (hlim.congr' he)
  intro z hz
  simpa [ha, hb] using haffine z hz

theorem affine_of_length_area_estimates {ι : Type*} {f : ℂ → ℂ} {D W : Set ℂ}
    {r s : ι → ℝ} {A : ℝ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hW : IsOpen W) (hne : W.Nonempty) (hbW : IsBounded W) (hWD : W ⊆ D)
    (hi : Integrable (fun z ↦ ‖deriv f z‖) (volume.restrict W))
    (hi2 : Integrable (fun z ↦ ‖deriv f z‖ ^ 2) (volume.restrict W))
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2))
    (hsource : (∫ _ in W, (1 : ℝ)) + Real.pi * (∑' j, r j ^ 2) ≤ A)
    (htarget : (∫ z in W, ‖deriv f z‖ ^ 2) + Real.pi * (∑' j, s j ^ 2) ≤ A)
    (hflux : 2 * A ≤ 2 * (∫ z in W, ‖deriv f z‖) +
      2 * Real.pi * (∑' j, r j * s j)) :
    (∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ D, f z = a * z + b) ∧ (∀ j, r j = s j) := by
  let : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.mpr hbW.measure_lt_top.ne
  obtain ⟨hae, heq⟩ := equality_of_estimates hi hi2 hr hs hsource htarget hflux
  have hnorm := norm_deriv_eq_one_of_ae hD hf hW hWD hae
  exact ⟨affine_of_unit_derivative_on_open hD hc hf hW hne hWD hnorm, heq⟩

theorem identity_of_length_area_estimates {ι : Type*} {f : ℂ → ℂ} {D W : Set ℂ}
    {r s : ι → ℝ} {A : ℝ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hDinf : IsBounded Dᶜ)
    (hlim : Tendsto (fun z : ℂ ↦ f z - z) (cobounded ℂ) (𝓝 0))
    (hW : IsOpen W) (hne : W.Nonempty) (hbW : IsBounded W) (hWD : W ⊆ D)
    (hi : Integrable (fun z ↦ ‖deriv f z‖) (volume.restrict W))
    (hi2 : Integrable (fun z ↦ ‖deriv f z‖ ^ 2) (volume.restrict W))
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2))
    (hsource : (∫ _ in W, (1 : ℝ)) + Real.pi * (∑' j, r j ^ 2) ≤ A)
    (htarget : (∫ z in W, ‖deriv f z‖ ^ 2) + Real.pi * (∑' j, s j ^ 2) ≤ A)
    (hflux : 2 * A ≤ 2 * (∫ z in W, ‖deriv f z‖) +
      2 * Real.pi * (∑' j, r j * s j)) :
    (∀ z ∈ D, f z = z) ∧ (∀ j, r j = s j) := by
  obtain ⟨⟨a, b, _, hab⟩, heq⟩ :=
    affine_of_length_area_estimates hD hc hf hW hne hbW hWD
      hi hi2 hr hs hsource htarget hflux
  exact ⟨eq_id_of_affine_and_principal_normalization hDinf hab hlim, heq⟩

end LengthArea

lemma real_det_smulRight (c : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h0 : Complex.basisOneI 0 = 1 := by simp [Complex.coe_basisOneI]
  have h1 : Complex.basisOneI 1 = Complex.I := by simp [Complex.coe_basisOneI]
  have hrepr : ∀ v : ℂ, (Complex.basisOneI.repr v) 0 = v.re ∧ (Complex.basisOneI.repr v) 1 = v.im := by
    intro v
    have hv : v = v.re • Complex.basisOneI 0 + v.im • Complex.basisOneI 1 := by
      simp [h0, h1, Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hv]
    simp
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI]
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply]
  have hmap : ∀ x : ℂ, (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).toLinearMap) x = x * c :=
    fun _ => rfl
  rw [hmap, hmap, h0, h1, one_mul, (hrepr c).1, (hrepr c).2, (hrepr (Complex.I * c)).1, (hrepr (Complex.I * c)).2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma volume_ball_eq (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma tsum_ofReal_balls {I : Type} [Countable I] (c : I → ℂ) (r : I → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hd : Pairwise (Disjoint on fun j => ball (c j) (r j))) :
    volume (⋃ j, ball (c j) (r j)) = ∑' j, ENNReal.ofReal (Real.pi * r j ^ 2) := by
  rw [measure_iUnion hd (fun j => measurableSet_ball)]
  exact tsum_congr fun j => volume_ball_eq (c j) (hr j)

lemma real_of_bound {I : Type} (g : I → ℝ) (hg : ∀ j, 0 ≤ g j) (x A : ℝ) (hx : 0 ≤ x) (hA : 0 ≤ A)
    (h : ENNReal.ofReal x + ∑' j, ENNReal.ofReal (g j) ≤ ENNReal.ofReal A) :
    Summable g ∧ x + ∑' j, g j ≤ A := by
  have hfin : (∑' j, ENNReal.ofReal (g j)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_add_self h)
  have hs : Summable g := by
    have := ENNReal.summable_toReal hfin
    simpa only [ENNReal.toReal_ofReal (hg _)] using this
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hg hs, ← ENNReal.ofReal_add hx (tsum_nonneg hg)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hA).1 h

lemma flux_limit {I : Type} (r s : I → ℝ) (hrs : ∀ j, 0 ≤ r j * s j) (hsum : Summable (fun j => r j * s j))
    (A B : ℝ)
    (h : ∀ S : Finset I, A ≤ B + 2 * Real.pi * (∑ j ∈ S, r j * s j) +
      16 * (∑' j : {j // j ∉ S}, r j * s j)) :
    A ≤ B + 2 * Real.pi * (∑' j, r j * s j) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht := tendsto_tsum_compl_atTop_zero (fun j => r j * s j)
  obtain ⟨S, hS⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < ε / 16 by positivity))).exists
  have hle : (∑ j ∈ S, r j * s j) ≤ ∑' j, r j * s j := hsum.sum_le_tsum S (fun j _ => hrs j)
  have h1 := h S
  have hpi := Real.pi_pos
  nlinarith

theorem solution_H3 : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H3 := by
  intro I hI a b r s R D f hR hO hvol hyp
  obtain ⟨hDo, hDc, hfd, hinj, hext, hne, hr0, hs0, hda, hDa, haR, hdb, hfb, hflux⟩ := hyp
  set W : Set ℂ := D ∩ ball 0 R with hWdef
  have hWo : IsOpen W := hDo.inter isOpen_ball
  have hWm : MeasurableSet W := hWo.measurableSet
  have hWD : W ⊆ D := inter_subset_left
  have hWb : IsBounded W := isBounded_ball.subset inter_subset_right
  have hWfin : volume W ≠ ⊤ := hWb.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWfin
  -- Jacobian identity
  have hderiv : ∀ x ∈ W, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f x)).restrictScalars ℝ) W x := by
    intro x hx
    have hd : DifferentiableAt ℂ f x := hfd.differentiableAt (hDo.mem_nhds (hWD hx))
    exact (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hJ := lintegral_abs_det_fderiv_eq_addHaar_image volume hWm hderiv (hinj.mono hWD)
  simp only [real_det_smulRight, abs_pow, abs_norm] at hJ
  -- target geometry
  have hfW_sub : f '' W ⊆ (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, hzw⟩
    have hzD : z ∈ D := hext hz
    have := hinj hzD (hWD hw) hzw
    subst this
    exact hz (ball_subset_closedBall hw.2)
  have hballs_sub : (⋃ j, ball (b j) (s j)) ⊆ (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ := by
    intro y hy hy'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    obtain ⟨z, hz, rfl⟩ := hy'
    exact (hfb j).ne_of_mem ⟨z, hext hz, rfl⟩ hj rfl
  have hdisjT : Disjoint (f '' W) (⋃ j, ball (b j) (s j)) := by
    rw [disjoint_iUnion_right]
    intro j
    exact (hfb j).mono_left (image_mono hWD)
  have htargetE : volume (f '' W) + ∑' j, ENNReal.ofReal (Real.pi * s j ^ 2) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [← tsum_ofReal_balls b s hs0 hdb,
      ← measure_union hdisjT (MeasurableSet.iUnion fun j => measurableSet_ball)]
    exact (measure_mono (union_subset hfW_sub hballs_sub)).trans hvol
  -- source geometry
  have hdisjS : Disjoint W (⋃ j, ball (a j) (r j)) := by
    rw [disjoint_iUnion_right]
    intro j
    exact (hDa j).mono_left hWD
  have hsourceE : volume W + ∑' j, ENNReal.ofReal (Real.pi * r j ^ 2) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [← tsum_ofReal_balls a r hr0 hda,
      ← measure_union hdisjS (MeasurableSet.iUnion fun j => measurableSet_ball),
      ← volume_ball_eq 0 hR.le]
    exact measure_mono (union_subset inter_subset_right (iUnion_subset haR))
  -- integrability
  have hmeas : Measurable (fun z => ‖deriv f z‖) := (measurable_deriv f).norm
  have hlt : (∫⁻ z in W, ENNReal.ofReal (‖deriv f z‖ ^ 2)) < ⊤ := by
    rw [hJ]
    exact lt_of_le_of_lt (le_trans le_self_add htargetE) ENNReal.ofReal_lt_top
  have hi2 : Integrable (fun z => ‖deriv f z‖ ^ 2) (volume.restrict W) := by
    refine ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
    exact hlt
  have hi : Integrable (fun z => ‖deriv f z‖) (volume.restrict W) := by
    refine Integrable.mono' ((integrable_const (1:ℝ)).add hi2) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, abs_norm, Pi.add_apply]
    nlinarith [sq_nonneg (‖deriv f z‖ - 1)]
  have hint2 : (∫ z in W, ‖deriv f z‖ ^ 2) = (volume (f '' W)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
      (hmeas.pow_const 2).aestronglyMeasurable, hJ]
  have hfWfin : volume (f '' W) ≠ ⊤ := ne_top_of_lt (lt_of_le_of_lt (le_trans le_self_add htargetE) ENNReal.ofReal_lt_top)
  have hRR : 0 ≤ Real.pi * R ^ 2 := by positivity
  obtain ⟨hsS, htR⟩ := real_of_bound (fun j => Real.pi * s j ^ 2) (fun j => by positivity)
    (volume (f '' W)).toReal (Real.pi * R ^ 2) ENNReal.toReal_nonneg hRR
    (by rw [ENNReal.ofReal_toReal hfWfin]; exact htargetE)
  obtain ⟨hrS, hsR⟩ := real_of_bound (fun j => Real.pi * r j ^ 2) (fun j => by positivity)
    (volume W).toReal (Real.pi * R ^ 2) ENNReal.toReal_nonneg hRR
    (by rw [ENNReal.ofReal_toReal hWfin]; exact hsourceE)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr2 : Summable (fun j => r j ^ 2) := (summable_mul_left_iff hpi).1 hrS
  have hs2 : Summable (fun j => s j ^ 2) := (summable_mul_left_iff hpi).1 hsS
  have hsource : (∫ _ in W, (1 : ℝ)) + Real.pi * (∑' j, r j ^ 2) ≤ Real.pi * R ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, ← tsum_mul_left]
    exact hsR
  have htarget : (∫ z in W, ‖deriv f z‖ ^ 2) + Real.pi * (∑' j, s j ^ 2) ≤ Real.pi * R ^ 2 := by
    rw [hint2, ← tsum_mul_left]
    exact htR
  have hrs := LengthArea.summable_mul_of_squares hr2 hs2
  have hflux' : 2 * (Real.pi * R ^ 2) ≤ 2 * (∫ z in W, ‖deriv f z‖) +
      2 * Real.pi * (∑' j, r j * s j) :=
    flux_limit r s (fun j => mul_nonneg (hr0 j) (hs0 j)) hrs _ _ hflux
  have hlim : Tendsto (fun z : ℂ => f z - z) (cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto tendsto_inv₀_cobounded
  have hDinf : IsBounded Dᶜ := isBounded_closedBall.subset (compl_subset_comm.mp hext)
  exact (LengthArea.identity_of_length_area_estimates hDo hDc hfd hDinf hlim hWo hne hWb hWD
    hi hi2 hr2 hs2 hsource htarget hflux').1

end LengthAreaPort

end

theorem OMA.solution : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H3 := LengthAreaPort.solution_H3
