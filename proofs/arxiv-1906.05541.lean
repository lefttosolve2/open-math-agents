import OMAStatements.S_arxiv_1906_05541
namespace SpectorRiesz
open Complex Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

open Complex Filter MeasureTheory Set
open scoped Topology

/-- A holomorphic function whose decay kills the three nonreal sides of a
large upper rectangle has zero integral along the real axis. -/
lemma integral_bottom_eq_zero {f : ℂ → ℂ}
    (hc : ContinuousOn f {z | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ f {z | 0 < z.im})
    (hints : Integrable (fun t : ℝ => f t))
    (hdecay : ∃ C : ℝ, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ z : ℂ,
        0 ≤ z.im → R ≤ ‖z‖ → ‖f z‖ ≤ C / R ^ 2) :
    (∫ t : ℝ, f t) = 0 := by
  obtain ⟨C, R₀, hC⟩ := hdecay
  let top (R : ℝ) := ∫ t in -R..R, f (t + R * I)
  let right (R : ℝ) := ∫ t in 0..R, f (R + t * I)
  let left (R : ℝ) := ∫ t in 0..R, f (-R + t * I)
  let bottom (R : ℝ) := ∫ t in -R..R, f (t : ℂ)
  have hb : Tendsto bottom atTop (𝓝 (∫ t : ℝ, f t)) :=
    intervalIntegral_tendsto_integral hints tendsto_neg_atTop_atBot tendsto_id
  have hcauchy (R : ℝ) (hR : 0 ≤ R) :
      bottom R = top R - I • right R + I • left R := by
    have hneg : -R ≤ R := by linarith
    have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      f (⟨-R, 0⟩ : ℂ) (⟨R, R⟩ : ℂ)
      (hc.mono (fun z hz => by
        rw [mem_reProdIm, uIcc_of_le hR] at hz
        exact hz.2.1))
      (hd.mono (fun z hz => by
        rw [mem_reProdIm, min_eq_left hR, max_eq_right hR] at hz
        exact hz.2.1))
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_neg] at h
    change bottom R - top R + I • right R - I • left R = 0 at h
    exact eq_of_sub_eq_zero (by linear_combination h)
  have hBound (R : ℝ) (hR : 0 < R) (hRR : R₀ ≤ R) :
      ‖bottom R‖ ≤ 4 * |C| / R := by
    have ht : ‖top R‖ ≤ (C / R ^ 2) * (2 * R) := by
      dsimp only [top]
      rw [show 2 * R = |R - -R| by rw [abs_of_nonneg (by linarith)]; ring]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t _
      have hIm : (((t : ℂ) + (R : ℂ) * I).im) = R := by simp
      refine hC R hRR _ (hIm.symm ▸ hR.le) ?_
      simpa only [hIm, abs_of_pos hR] using Complex.abs_im_le_norm ((t : ℂ) + (R : ℂ) * I)
    have hr : ‖right R‖ ≤ (C / R ^ 2) * R := by
      dsimp only [right]
      conv_rhs => enter [2]; rw [show R = |R - 0| by simp [abs_of_pos hR]]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le hR.le] at ht
      have hRe : (((R : ℂ) + (t : ℂ) * I).re) = R := by simp
      refine hC R hRR _ (by simpa using ht.1.le) ?_
      simpa only [hRe, abs_of_pos hR] using Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)
    have hl : ‖left R‖ ≤ (C / R ^ 2) * R := by
      dsimp only [left]
      conv_rhs => enter [2]; rw [show R = |R - 0| by simp [abs_of_pos hR]]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le hR.le] at ht
      have hRe : ((-(R : ℂ) + (t : ℂ) * I).re) = -R := by simp
      refine hC R hRR _ (by simpa using ht.1.le) ?_
      simpa only [hRe, abs_neg, abs_of_pos hR] using Complex.abs_re_le_norm (-(R : ℂ) + (t : ℂ) * I)
    rw [hcauchy R hR.le]
    calc
      _ ≤ ‖top R - I • right R‖ + ‖I • left R‖ := norm_add_le _ _
      _ ≤ (‖top R‖ + ‖I • right R‖) + ‖I • left R‖ :=
        add_le_add_left (norm_sub_le _ _) _
      _ ≤ 4 * |C| / R := by
        simp only [norm_smul, norm_I, one_mul]
        have hsum := add_le_add (add_le_add ht hr) hl
        calc
          _ ≤ _ := hsum
          _ = 4 * C / R := by field_simp; ring
          _ ≤ _ := by gcongr; exact le_abs_self C
  have hsmall : Tendsto (fun R : ℝ => 4 * |C| / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnorm : Tendsto (fun R => ‖bottom R‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop R₀] with R hR hRR
      exact hBound R hR hRR
  exact norm_eq_zero.mp (tendsto_nhds_unique hb.norm hnorm)

private lemma integrable_of_quadratic_decay {g : ℝ → ℂ} (hg : Continuous g)
    {C R : ℝ} (hR : 1 ≤ R)
    (h : ∀ t, R ≤ |t| → ‖g t‖ ≤ C / |t| ^ 2) : Integrable g := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hg.continuousOn
  let K := max (2 * C) (|B| * (1 + R ^ 2))
  refine (integrable_inv_one_add_sq.const_mul K).mono' hg.aestronglyMeasurable ?_
  filter_upwards with t
  change ‖g t‖ ≤ K * (1 + t ^ 2)⁻¹
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  by_cases ht : R ≤ |t|
  · have ht' : 0 < |t| := zero_lt_one.trans_le (hR.trans ht)
    have hs : 1 ≤ |t| ^ 2 := by nlinarith [hR.trans ht]
    have hg' := (le_div_iff₀ (sq_pos_of_pos ht')).mp (h t ht)
    rw [sq_abs] at hg' hs
    refine le_trans ?_ (le_max_left _ _)
    nlinarith [mul_nonneg (norm_nonneg (g t)) (show 0 ≤ t ^ 2 - 1 by linarith)]
  · have ht' : |t| ≤ R := le_of_lt (lt_of_not_ge ht)
    have hb : ‖g t‖ ≤ |B| := (hB t (abs_le.mp ht')).trans (le_abs_self _)
    have hsq : t ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs t]
      gcongr
    exact (mul_le_mul hb (add_le_add_right hsq 1) hp.le (abs_nonneg _)).trans (le_max_right _ _)

private noncomputable def poleCorrection (z : ℂ) : ℂ := (1 - I * z)⁻¹

private lemma poleCorrection_le {z : ℂ} (hz : 0 ≤ z.im) (h : z ≠ 0) :
    ‖poleCorrection z‖ ≤ ‖z‖⁻¹ := by
  have hw : ‖z‖ ≤ ‖1 - I * z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, I_re, I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    nlinarith
  exact (by unfold poleCorrection; rw [norm_inv]; exact inv_anti₀ (norm_pos_iff.mpr h) hw)

private lemma poleCorrection_differentiable {z : ℂ} (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ poleCorrection z := by
  unfold poleCorrection
  apply ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).inv
  intro e
  have h := congrArg Complex.re e
  simp at h
  linarith

private lemma neg_reflection_integrable {u : ℝ → ℝ} (hu : Integrable u) :
    Integrable (fun t => u (-t)) := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨continuous_neg.measurable, Measure.map_neg_eq_self _⟩
  exact hneg.integrable_comp_of_integrable hu

/-- The Hilbert transform at the origin of the imaginary part of a decaying
upper-half-plane function equals the negative of its real part there. -/
lemma hilbert_origin_of_holomorphic {A : ℂ → ℂ}
    (hA : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ A z)
    (hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ z : ℂ,
        0 ≤ z.im → R ≤ ‖z‖ → ‖A z‖ ≤ C / R) :
    let h (t : ℝ) := ((A (-↑t)).im - (A ↑t).im) / t
    IntegrableOn h (Ioi 0) ∧ (∫ t in Ioi 0, h t) = -Real.pi * (A 0).re := by
  obtain ⟨C, _, R₀, hdecay⟩ := hdecay
  let F (z : ℂ) := A z - A 0 * poleCorrection z
  let G := Function.update (fun z : ℂ => F z / z) 0 (deriv F 0)
  have hF0 : F 0 = 0 := by simp [F, poleCorrection]
  have hF (z : ℂ) (hz : 0 ≤ z.im) : DifferentiableAt ℂ F z :=
    (hA z hz).sub ((differentiableAt_const _).mul (poleCorrection_differentiable hz))
  have hG0 : ContinuousAt G 0 := by
    have hh := (hF 0 (by simp)).hasDerivAt.continuousAt_div
    simpa [G, hF0] using hh
  have hG (z : ℂ) (hz : 0 ≤ z.im) (hnz : z ≠ 0) : DifferentiableAt ℂ G z := by
    refine ((hF z hz).div differentiableAt_id hnz).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hnz] with w hw
    exact Function.update_of_ne hw _ _
  have hGc : ContinuousOn G {z | 0 ≤ z.im} := by
    intro z hz
    by_cases h : z = 0
    · exact h ▸ hG0.continuousWithinAt
    · exact (hG z hz h).continuousAt.continuousWithinAt
  have hGd : DifferentiableOn ℂ G {z | 0 < z.im} := by
    intro z hz
    exact (hG z hz.le (fun h => by subst z; simp at hz)).differentiableWithinAt
  let R₁ := max R₀ 1
  have hGdecay (R : ℝ) (hR : R₁ ≤ R) (z : ℂ) (hz : 0 ≤ z.im) (hRz : R ≤ ‖z‖) :
      ‖G z‖ ≤ (C + ‖A 0‖) / R ^ 2 := by
    have hRpos : 0 < R := zero_lt_one.trans_le ((le_max_right _ _).trans hR)
    have hzpos : 0 < ‖z‖ := hRpos.trans_le hRz
    have hzn := norm_pos_iff.mp hzpos
    rw [show G z = F z / z from Function.update_of_ne hzn _ _, norm_div]
    have hcorr := poleCorrection_le hz hzn
    calc
      _ ≤ (‖A z‖ + ‖A 0‖ * ‖poleCorrection z‖) / ‖z‖ := by
        apply div_le_div_of_nonneg_right _ hzpos.le
        simpa [F, norm_mul] using norm_sub_le (A z) (A 0 * poleCorrection z)
      _ ≤ (C / R + ‖A 0‖ * R⁻¹) / R := by
        calc
          _ ≤ (‖A z‖ + ‖A 0‖ * ‖poleCorrection z‖) / R :=
            div_le_div_of_nonneg_left (by positivity) hRpos hRz
          _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hRpos.le
            apply add_le_add (hdecay R ((le_max_left _ _).trans hR) z hz hRz)
            exact mul_le_mul_of_nonneg_left (hcorr.trans (inv_anti₀ hRpos hRz)) (norm_nonneg _)
      _ = _ := by field_simp
  have hGreal : Continuous (fun t : ℝ => G (t : ℂ)) := by
    rw [← continuousOn_univ]
    exact hGc.comp continuous_ofReal.continuousOn (fun t _ => by simp)
  have hGi : Integrable (fun t : ℝ => G (t : ℂ)) := by
    apply integrable_of_quadratic_decay hGreal (C := C + ‖A 0‖) (le_max_right _ _)
    intro t ht
    exact hGdecay |t| ht (t : ℂ) (by simp) (by simp)
  have hGzero : (∫ t : ℝ, G (t : ℂ)) = 0 :=
    integral_bottom_eq_zero hGc hGd hGi ⟨_, R₁, hGdecay⟩
  let u (t : ℝ) := (G (t : ℂ)).im
  have hui : Integrable u := hGi.im
  have huz : (∫ t : ℝ, u t) = 0 := by
    change (∫ t : ℝ, RCLike.im (G (t : ℂ))) = 0
    rw [integral_im hGi, hGzero, map_zero]
  have huneg := neg_reflection_integrable hui
  have hpair : (∫ t in Ioi (0 : ℝ), u t + u (-t)) = 0 := by
    rw [integral_add hui.integrableOn huneg.integrableOn, integral_comp_neg_Ioi, neg_zero,
      add_comm, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hui.integrableOn hui.integrableOn, Iic_union_Ioi, Measure.restrict_univ, huz]
  let r (t : ℝ) := (2 * (A 0).re) * (1 + t ^ 2)⁻¹
  let h (t : ℝ) := ((A (-↑t)).im - (A ↑t).im) / t
  have hRI : IntegrableOn r (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  have hEq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : u t + u (-t) = -h t - r t := by
    have ht' : t ≠ 0 := ht.out.ne'
    dsimp [u, G]
    rw [Function.update_of_ne (ofReal_ne_zero.mpr ht'),
      Function.update_of_ne (ofReal_ne_zero.mpr (neg_ne_zero.mpr ht'))]
    simp only [F, poleCorrection, div_eq_mul_inv, mul_im, sub_re, sub_im,
      inv_re, inv_im, normSq_ofReal, ofReal_re, ofReal_im, one_re, one_im, I_re, I_im,
      mul_re, zero_mul, mul_zero, one_mul, sub_zero, zero_sub, zero_add, neg_neg]
    unfold h r
    rw [normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, I_re, I_im, ofReal_re,
      ofReal_im, zero_mul, mul_zero, one_mul, sub_zero, zero_sub, zero_add]
    push_cast
    field_simp
    ring
  have hHi : IntegrableOn h (Ioi 0) := by
    refine (((hui.add huneg).integrableOn (s := Ioi 0)).add hRI).neg.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change -(u t + u (-t) + r t) = h t
    linarith [hEq t ht]
  refine ⟨hHi, ?_⟩
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hEq
  rw [hpair] at he
  change 0 = ∫ t in Ioi (0 : ℝ), (-h) t - r t at he
  rw [integral_sub hHi.neg hRI] at he
  have hn := integral_neg (μ := (volume : Measure ℝ).restrict (Ioi 0)) h
  rw [show (∫ t in Ioi (0 : ℝ), (-h) t) = _ from hn] at he
  have hRv : (∫ t in Ioi (0 : ℝ), r t) = (A 0).re * Real.pi := by
    dsimp [r]
    rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    ring
  change (∫ t in Ioi (0 : ℝ), h t) = _
  linarith


/-- The absolutely convergent paired integral giving the Hilbert transform. -/
lemma hilbert_integral_of_holomorphic {A : ℂ → ℂ}
    (hA : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ A z)
    (hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ z : ℂ,
        0 ≤ z.im → R ≤ ‖z‖ → ‖A z‖ ≤ C / R) (x : ℝ) :
    let h (t : ℝ) := ((A ((x : ℂ) - (t : ℂ))).im - (A ((x : ℂ) + (t : ℂ))).im) / t
    IntegrableOn h (Ioi 0) ∧ (∫ t in Ioi 0, h t) = -Real.pi * (A (x : ℂ)).re := by
  let B (z : ℂ) := A ((x : ℂ) + z)
  have hB (z : ℂ) (hz : 0 ≤ z.im) : DifferentiableAt ℂ B z := by
    apply (hA ((x : ℂ) + z) (by simpa using hz)).comp
    exact (differentiableAt_const _).add differentiableAt_id
  obtain ⟨C, hC, R₀, hD⟩ := hdecay
  have hBD : ∃ C : ℝ, 0 ≤ C ∧ ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ z : ℂ,
      0 ≤ z.im → R ≤ ‖z‖ → ‖B z‖ ≤ C / R := by
    refine ⟨2 * C, by positivity, max (2 * R₀) (2 * |x|), ?_⟩
    intro R hR z hz hzn
    have hR₀ := (le_max_left (2 * R₀) (2 * |x|)).trans hR
    have hx := (le_max_right (2 * R₀) (2 * |x|)).trans hR
    have htri : ‖z‖ ≤ ‖(x : ℂ) + z‖ + |x| := by
      simpa using norm_sub_le ((x : ℂ) + z) (x : ℂ)
    calc
      _ ≤ C / (R / 2) := hD (R / 2) (by linarith) _ (by simpa using hz) (by linarith)
      _ = _ := by ring
  simpa [B, sub_eq_add_neg] using hilbert_origin_of_holomorphic hB hBD

open scoped ENNReal NNReal

noncomputable def poleDen (δ c : ℝ) (z : ℂ) : ℂ := δ - I * (z - c)

noncomputable def poleSum {n : ℕ} (δ w : ℝ) (c : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ j, (w : ℂ) * (poleDen δ (c j) z)⁻¹

noncomputable def logPoleSum {n : ℕ} (δ w : ℝ) (c : Fin n → ℝ) (z : ℂ) : ℂ :=
  Complex.log (1 + poleSum δ w c z)

private lemma poleDen_re (δ c : ℝ) (z : ℂ) :
    (poleDen δ c z).re = δ + z.im := by
  simp [poleDen, sub_re, mul_re, sub_im]

private lemma poleDen_im (δ c : ℝ) (z : ℂ) :
    (poleDen δ c z).im = -(z.re - c) := by
  simp [poleDen, sub_im, mul_im, sub_re]

private lemma poleDen_ne {δ : ℝ} (hδ : 0 < δ) (c : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    poleDen δ c z ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [poleDen_re, zero_re] at hr
  linarith

private lemma pole_term_re_nonneg {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w)
    (c : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ ((w : ℂ) * (poleDen δ c z)⁻¹).re := by
  rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_re, poleDen_re]
  have hsq := normSq_nonneg (poleDen δ c z)
  positivity

private lemma one_add_poleSum_re_pos {n : ℕ} {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w)
    (c : Fin n → ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    0 < (1 + poleSum δ w c z).re := by
  rw [add_re, one_re, poleSum, re_sum]
  have : 0 ≤ ∑ j : Fin n, ((w : ℂ) * (poleDen δ (c j) z)⁻¹).re :=
    Finset.sum_nonneg fun j _ => pole_term_re_nonneg hδ hw (c j) hz
  linarith

private lemma poleDen_differentiable (δ c : ℝ) (z : ℂ) :
    DifferentiableAt ℂ (poleDen δ c) z := by
  unfold poleDen
  fun_prop

private lemma poleSum_differentiable {n : ℕ} {δ w : ℝ} (hδ : 0 < δ)
    (c : Fin n → ℝ) (z : ℂ) (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ (poleSum δ w c) z := by
  unfold poleSum
  refine DifferentiableAt.fun_sum (u := Finset.univ) ?_
  intro j _
  exact (differentiableAt_const (w : ℂ)).mul
    ((poleDen_differentiable δ (c j) z).inv (poleDen_ne hδ (c j) hz))

lemma logPoleSum_differentiable {n : ℕ} {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w)
    (c : Fin n → ℝ) (z : ℂ) (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ (logPoleSum δ w c) z := by
  have hslit : 1 + poleSum δ w c z ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (one_add_poleSum_re_pos hδ hw c hz))
  let g (u : ℂ) : ℂ := 1 + poleSum δ w c u
  have hg : DifferentiableAt ℂ g z :=
    (differentiableAt_const (1 : ℂ)).add (poleSum_differentiable hδ c z hz)
  have hl : DifferentiableAt ℂ Complex.log (g z) := differentiableAt_log hslit
  exact DifferentiableAt.fun_comp' (f := g) (g := Complex.log) z hl hg

lemma logPoleSum_im_bound {n : ℕ} {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w)
    (c : Fin n → ℝ) (z : ℂ) (hz : 0 ≤ z.im) :
    |(logPoleSum δ w c z).im| < Real.pi / 2 := by
  rw [logPoleSum, log_im, abs_arg_lt_pi_div_two_iff]
  exact Or.inl (one_add_poleSum_re_pos hδ hw c hz)

lemma logPoleSum_re_bound {n : ℕ} {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w)
    (c : Fin n → ℝ) (j : Fin n) (x : ℝ) (hx : |x - c j| ≤ δ) :
    Real.log (1 + w / (2 * δ)) ≤ (logPoleSum δ w c (x : ℂ)).re := by
  have hsqpos := normSq_pos.mpr (poleDen_ne hδ (c j) (z := (x : ℂ)) (by simp))
  have hsq : normSq (poleDen δ (c j) (x : ℂ)) ≤ 2 * δ ^ 2 := by
    rw [normSq_apply, poleDen_re, poleDen_im, ofReal_re, ofReal_im, add_zero]
    have hxs : |x - c j| ^ 2 ≤ δ ^ 2 := by gcongr
    rw [sq_abs] at hxs
    nlinarith
  have hterm : w / (2 * δ) ≤ ((w : ℂ) * (poleDen δ (c j) (x : ℂ))⁻¹).re := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_re, poleDen_re, ofReal_im, add_zero]
    calc
      _ = w * (δ / (2 * δ ^ 2)) := by field_simp
      _ ≤ _ := by gcongr
  have hsum : ((w : ℂ) * (poleDen δ (c j) (x : ℂ))⁻¹).re ≤
      (poleSum δ w c (x : ℂ)).re := by
    rw [poleSum, re_sum]
    apply Finset.single_le_sum (fun i _ => pole_term_re_nonneg hδ hw (c i) (by simp))
    exact Finset.mem_univ j
  rw [logPoleSum, log_re]
  apply Real.log_le_log (by positivity)
  apply le_trans _ (re_le_norm _)
  rw [add_re, one_re]
  exact add_le_add_right (hterm.trans hsum) 1


lemma logPoleSum_decay {n : ℕ} {δ w M : ℝ} (hw : 0 ≤ w)
    (c : Fin n → ℝ) (hc : ∀ j, |c j| ≤ M)
    (hδ : 0 < δ) {R : ℝ} (hR : 0 < R) (hRM : 2 * M ≤ R)
    (hRw : 4 * (n : ℝ) * w ≤ R) {z : ℂ} (hz : 0 ≤ z.im) (hzn : R ≤ ‖z‖) :
    ‖logPoleSum δ w c z‖ ≤ 3 * (n : ℝ) * w / R := by
  have hterm (j : Fin n) : ‖(w : ℂ) * (poleDen δ (c j) z)⁻¹‖ ≤ w * (2 / R) := by
    have hp := poleDen_ne hδ (c j) hz
    have hnorm : ‖z - (c j : ℂ)‖ ≤ ‖poleDen δ (c j) z‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, poleDen_re, poleDen_im]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
      nlinarith
    have htri : ‖z‖ ≤ ‖z - (c j : ℂ)‖ + |c j| := by
      simpa using norm_add_le (z - (c j : ℂ)) (c j : ℂ)
    have hbound : R / 2 ≤ ‖poleDen δ (c j) z‖ := by linarith [hc j]
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hw]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [← one_div, div_le_div_iff₀ (norm_pos_iff.mpr hp) hR]
    linarith
  have hsum : ‖poleSum δ w c z‖ ≤ (2 * (n : ℝ) * w) / R := by
    unfold poleSum
    calc
      _ ≤ ∑ j, ‖(w : ℂ) * (poleDen δ (c j) z)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, w * (2 / R) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = _ := by simp; ring
  have hhalf : ‖poleSum δ w c z‖ ≤ 1 / 2 := by
    refine hsum.trans ((div_le_iff₀ hR).2 ?_)
    linarith
  unfold logPoleSum
  calc
    _ ≤ (3 / 2) * ‖poleSum δ w c z‖ := Complex.norm_log_one_add_half_le_self hhalf
    _ ≤ (3 / 2) * (2 * (n : ℝ) * w / R) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring


lemma hilbert_logPoleSum {n : ℕ} {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w)
    (c : Fin n → ℝ) (x : ℝ) :
    let h (t : ℝ) := ((logPoleSum δ w c ((x : ℂ) - (t : ℂ))).im -
      (logPoleSum δ w c ((x : ℂ) + (t : ℂ))).im) / t
    IntegrableOn h (Ioi 0) ∧ (∫ t in Ioi 0, h t) = -Real.pi * (logPoleSum δ w c (x : ℂ)).re := by
  apply hilbert_integral_of_holomorphic (logPoleSum_differentiable hδ hw c)
  let M := ∑ j, |c j|
  have hM (j : Fin n) : |c j| ≤ M :=
    Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ j)
  refine ⟨3 * (n : ℝ) * w, by positivity, max 1 (max (2 * M) (4 * (n : ℝ) * w)), ?_⟩
  intro R hR z hz hzn
  have h1 := (le_max_left 1 _).trans hR
  have h2 := (le_max_right 1 _).trans hR
  exact logPoleSum_decay hw c hM hδ (by linarith)
    ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) hz hzn

section Transverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

private noncomputable def transverseProfile (z : E) : ℝ :=
  (1 + ‖z‖ ^ 2) ^ (-(Module.finrank ℝ E + 2 : ℝ) / 2)

noncomputable def transverseConstant : ℝ := ∫ z : E, transverseProfile z ∂μ

lemma transverseConstant_pos : 0 < transverseConstant μ := by
  unfold transverseConstant
  have hi : Integrable (transverseProfile : E → ℝ) μ := by
    unfold transverseProfile
    exact integrable_rpow_neg_one_add_norm_sq (μ := μ) (r := (Module.finrank ℝ E : ℝ) + 2) (by linarith)
  refine integral_pos_of_integrable_nonneg_nonzero (x := (0 : E)) ?_ hi ?_ ?_
  · unfold transverseProfile
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (show ContinuousAt (fun z : E => 1 + ‖z‖ ^ 2) x from by fun_prop).rpow_const
      (Or.inl (by positivity))
  · intro x
    unfold transverseProfile
    positivity
  · simp [transverseProfile]

lemma transverse_integral {a : ℝ} (ha : 0 < a) :
    (∫ z : E, a * (a ^ 2 + ‖z‖ ^ 2) ^ (-(Module.finrank ℝ E + 2 : ℝ) / 2) ∂μ) =
      transverseConstant μ / a := by
  let m := Module.finrank ℝ E
  have hk (z : E) : a * (a ^ 2 + ‖z‖ ^ 2) ^ (-(m + 2 : ℝ) / 2) =
      (a ^ (-(m : ℝ) - 1)) * transverseProfile (a⁻¹ • z) := by
    have heq : a ^ 2 + ‖z‖ ^ 2 = a ^ 2 * (1 + ‖a⁻¹ • z‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      field_simp
    rw [heq, Real.mul_rpow (by positivity) (by positivity), transverseProfile]
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
    change a * (a ^ ((2 : ℝ) * (-(m + 2 : ℝ) / 2)) *
      (1 + ‖a⁻¹ • z‖ ^ 2) ^ (-(m + 2 : ℝ) / 2)) = _
    rw [← mul_assoc, mul_comm a (a ^ _), ← Real.rpow_add_one ha.ne']
    congr 2
    nlinarith
  simp_rw [show Module.finrank ℝ E = m from rfl, hk]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ _ ha.le]
  rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast a, ← Real.rpow_add ha]
  rw [show -(m : ℝ) - 1 + (m : ℝ) = -1 by ring, Real.rpow_neg_one, mul_comm, ← div_eq_mul_inv]
  rfl

end Transverse


/-- Removing smaller neighborhoods of the origin preserves an absolutely convergent integral. -/
lemma tendsto_integral_excluding_small_sets {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g ρ : X → ℝ} (hg : Integrable g μ)
    (hρ : Measurable ρ) (hpos : ∀ᵐ x ∂μ, 0 < ρ x) :
    Tendsto (fun ε : ℝ => ∫ x in {x | ε < ρ x}, g x ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, g x ∂μ)) := by
  have hm (ε : ℝ) : MeasurableSet {x | ε < ρ x} := measurableSet_lt measurable_const hρ
  simp_rw [← integral_indicator (hm _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
  · exact Eventually.of_forall (fun ε => hg.aestronglyMeasurable.indicator (hm ε))
  · exact Eventually.of_forall (fun ε => ae_of_all μ (fun x => norm_indicator_le_norm_self _ _))
  · exact hg.norm
  · filter_upwards [hpos] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hx)] with ε hε
    exact (indicator_of_mem (show x ∈ {x | ε < ρ x} from hε) g).symm

section SymmetricTransverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

noncomputable def transverseKernel (a : ℝ) (z : E) : ℝ :=
  a * (a ^ 2 + ‖z‖ ^ 2) ^ (-(Module.finrank ℝ E + 2 : ℝ) / 2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma transverseKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (z : E) :
    0 ≤ transverseKernel a z := by
  unfold transverseKernel
  positivity

lemma transverseKernel_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (transverseKernel (E := E) a) μ := by
  let m := Module.finrank ℝ E
  have hi : Integrable (transverseProfile : E → ℝ) μ := by
    unfold transverseProfile
    exact integrable_rpow_neg_one_add_norm_sq (μ := μ) (r := (m : ℝ) + 2) (by linarith)
  have hs := (integrable_comp_smul_iff μ (transverseProfile : E → ℝ)
    (inv_ne_zero ha.ne')).mpr hi
  refine (hs.const_mul (a ^ (-(m : ℝ) - 1))).congr (ae_of_all _ fun z => ?_)
  change a ^ (-(m : ℝ) - 1) * transverseProfile (a⁻¹ • z) = transverseKernel a z
  unfold transverseKernel
  symm
  have heq : a ^ 2 + ‖z‖ ^ 2 = a ^ 2 * (1 + ‖a⁻¹ • z‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    field_simp
  rw [heq, Real.mul_rpow (by positivity) (by positivity), transverseProfile]
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
  change a * (a ^ ((2 : ℝ) * (-(m + 2 : ℝ) / 2)) *
      (1 + ‖a⁻¹ • z‖ ^ 2) ^ (-(m + 2 : ℝ) / 2)) = _
  rw [← mul_assoc, mul_comm a (a ^ _), ← Real.rpow_add_one ha.ne']
  congr 2
  nlinarith

lemma symmetric_kernel_integrable {d : ℝ → ℝ} {q : E → ℝ}
    (hd : Measurable d) (hq : Measurable q) (hqbound : ∀ z, ‖q z‖ ≤ 1)
    (hi : IntegrableOn (fun a : ℝ => d a / a) (Ioi 0)) :
    Integrable (fun p : ℝ × E => d p.1 * transverseKernel p.1 p.2 * q p.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod μ) := by
  let g (p : ℝ × E) := d p.1 * transverseKernel p.1 p.2 * q p.2
  have hg : Measurable g := by unfold g transverseKernel; fun_prop
  apply (integrable_prod_iff (f := g) hg.aestronglyMeasurable).mpr
  have hp : ∀ᵐ a : ℝ ∂(volume.restrict (Ioi 0)), 0 < a := ae_restrict_mem measurableSet_Ioi
  have hs {a : ℝ} (ha : 0 < a) : Integrable (fun z : E => g (a, z)) μ := by
    apply ((transverseKernel_integrable μ ha).const_mul ‖d a‖).mono'
    · exact (hg.comp measurable_prodMk_left).aestronglyMeasurable
    · filter_upwards with z
      change ‖d a * transverseKernel a z * q z‖ ≤ ‖d a‖ * transverseKernel a z
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (transverseKernel_nonneg ha.le z)]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (transverseKernel_nonneg ha.le z)) (hqbound z)
  refine ⟨hp.mono (fun a ha => hs ha), ?_⟩
  apply (hi.norm.const_mul (transverseConstant μ)).mono'
  · exact hg.norm.aestronglyMeasurable.integral_prod_right'
  · filter_upwards [hp] with a ha
    have hi' := (transverseKernel_integrable μ ha).const_mul ‖d a‖
    have h1 : (∫ z, ‖g (a, z)‖ ∂μ) ≤ ∫ z, ‖d a‖ * transverseKernel a z ∂μ := by
      apply integral_mono (hs ha).norm hi'
      intro z
      change ‖d a * transverseKernel a z * q z‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (transverseKernel_nonneg ha.le z)]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (transverseKernel_nonneg ha.le z)) (hqbound z)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine h1.trans_eq ?_
    rw [integral_const_mul]
    change ‖d a‖ * (∫ z : E, a * (a ^ 2 + ‖z‖ ^ 2) ^ (-(Module.finrank ℝ E + 2 : ℝ) / 2) ∂μ) = _
    rw [transverse_integral μ ha]
    change _ = transverseConstant μ * ‖d a / a‖
    rw [norm_div, Real.norm_of_nonneg ha.le]
    ring

end SymmetricTransverse


/-- An error absent near zero, bounded on the middle scale, and quadratically decaying. -/
lemma cutoff_error_bound {e : ℝ → ℝ} (he : Measurable e) {L : ℝ} (hL : 0 < L)
    (hzero : ∀ t ∈ Ioc (0 : ℝ) (L / 8), e t = 0)
    (hmiddle : ∀ t > 0, ‖e t‖ ≤ Real.pi / t)
    (htail : ∀ t ≥ 4 * L, ‖e t‖ ≤ 12 * L / t ^ 2) :
    IntegrableOn e (Ioi (0 : ℝ)) ∧
      ‖∫ t in Ioi (0 : ℝ), e t‖ ≤ (136 * Real.pi + 24) * Real.pi := by
  let K := 136 * Real.pi + 24
  let q (t : ℝ) := (1 + t ^ 2)⁻¹
  let g (t : ℝ) := K / L * q (L⁻¹ * t)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hgi : Integrable g := by
    have hi := (integrable_comp_mul_left_iff q (inv_ne_zero hL.ne')).mpr
      (show Integrable q from integrable_inv_one_add_sq)
    exact hi.const_mul (K / L)
  have hg (t : ℝ) : 0 ≤ g t := by
    dsimp [g, q]
    positivity
  have hdom (t : ℝ) (ht : 0 < t) : ‖e t‖ ≤ g t := by
    change ‖e t‖ ≤ K / L * (1 + (L⁻¹ * t) ^ 2)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases h : t ≤ L / 8
    · rw [hzero t ⟨ht, h⟩, norm_zero, zero_mul]
      positivity
    · by_cases h' : t ≤ 4 * L
      · have hmid : ‖e t‖ ≤ 8 * Real.pi / L := by
          refine (hmiddle t ht).trans ?_
          rw [div_le_div_iff₀ ht hL]
          nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ t - L / 8 by linarith)]
        have hratio : (L⁻¹ * t) ^ 2 ≤ 16 := by
          have hrat : L⁻¹ * t ≤ 4 := by rw [← div_eq_inv_mul]; exact (div_le_iff₀ hL).2 h'
          nlinarith [show 0 ≤ L⁻¹ * t by positivity]
        calc
          _ ≤ (8 * Real.pi / L) * 17 := by
            exact mul_le_mul hmid (by linarith) (by positivity) (by positivity)
          _ ≤ _ := by
            rw [le_div_iff₀ hL, div_mul_eq_mul_div, div_mul_cancel₀ _ hL.ne']
            dsimp [K]
            linarith
      · have hLt : L ≤ t := by linarith
        have hratio : 1 ≤ (L⁻¹ * t) ^ 2 := by
          have hrat : 1 ≤ L⁻¹ * t := by
            rw [← div_eq_inv_mul]
            exact (le_div_iff₀ hL).2 (by simpa using hLt)
          nlinarith
        calc
          _ ≤ (12 * L / t ^ 2) * (2 * (L⁻¹ * t) ^ 2) :=
            mul_le_mul (htail t (le_of_not_ge h')) (by linarith) (by positivity) (by positivity)
          _ = 24 / L := by field_simp; ring
          _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hL.le
            dsimp [K]
            linarith [Real.pi_pos]
  have hi : IntegrableOn e (Ioi (0 : ℝ)) :=
    hgi.integrableOn.mono' he.aestronglyMeasurable (ae_restrict_iff' measurableSet_Ioi |>.mpr
      (ae_of_all _ fun t ht => hdom t ht))
  refine ⟨hi, (norm_integral_le_of_norm_le hgi.integrableOn ?_).trans ?_⟩
  · exact ae_restrict_iff' measurableSet_Ioi |>.mpr (ae_of_all _ fun t ht => hdom t ht)
  · refine (setIntegral_le_integral hgi (ae_of_all _ hg)).trans_eq ?_
    change (∫ t : ℝ, K / L * q (L⁻¹ * t)) = K * Real.pi
    rw [integral_const_mul, Measure.integral_comp_inv_mul_left q L, abs_of_nonneg hL.le, smul_eq_mul]
    change K / L * (L * ∫ t : ℝ, (1 + t ^ 2)⁻¹) = _
    rw [integral_univ_inv_one_add_sq]
    field_simp


lemma logPoleSum_translate {n : ℕ} (δ w : ℝ) (c : Fin n → ℝ) (x : ℝ) (z : ℂ) :
    logPoleSum δ w c ((x : ℂ) + z) = logPoleSum δ w (fun j => c j - x) z := by
  unfold logPoleSum poleSum
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  unfold poleDen
  push_cast
  congr 3
  ring

noncomputable def pairedDifference (f : ℝ → ℝ) (x t : ℝ) : ℝ := (f (x - t) - f (x + t)) / t

lemma pairedDifference_cutoff_logPoleSum {n : ℕ} {δ w L x : ℝ} (hδ : 0 < δ)
    (hw : 0 ≤ w) (hL : 0 < L) (hwN : (n : ℝ) * w = L)
    {c : Fin n → ℝ} (hc : ∀ j, |c j - x| ≤ L)
    {q : ℝ → ℝ} (hq : Measurable q) (hqb : ∀ y, q y ∈ Icc (0 : ℝ) 1)
    (hq1 : ∀ y, |y - x| ≤ L / 8 → q y = 1) :
    let A (y : ℝ) := (logPoleSum δ w c (y : ℂ)).im
    let f (y : ℝ) := q y * A y
    IntegrableOn (pairedDifference f x) (Ioi 0) ∧
      ‖(∫ t in Ioi (0 : ℝ), pairedDifference f x t) +
          Real.pi * (logPoleSum δ w c (x : ℂ)).re‖ ≤
        (136 * Real.pi + 24) * Real.pi := by
  let A (y : ℝ) := (logPoleSum δ w c (y : ℂ)).im
  have hA : Continuous A := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact Complex.continuous_im.continuousAt.comp
      ((logPoleSum_differentiable hδ hw c (y : ℂ) (by simp)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)
  let f (y : ℝ) := q y * A y
  let g (y : ℝ) := (q y - 1) * A y
  let e := pairedDifference g x
  have hg : Measurable g := (hq.sub measurable_const).mul hA.measurable
  have he : Measurable e := by unfold e pairedDifference; fun_prop
  have hge (y : ℝ) : ‖g y‖ ≤ ‖A y‖ := by
    rw [show g y = (q y - 1) * A y from rfl, norm_mul, Real.norm_eq_abs]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact abs_le.mpr ⟨by linarith [(hqb y).1], by linarith [(hqb y).2]⟩
  have hB (t : ℝ) (ht : 4 * L ≤ |t|) : ‖A (x + t)‖ ≤ 3 * L / |t| := by
    have htpos : 0 < |t| := by linarith
    have hnorm := logPoleSum_decay hw (fun j => c j - x) hc hδ htpos
      (show 2 * L ≤ |t| by linarith) (show 4 * (n : ℝ) * w ≤ |t| by nlinarith) (z := (t : ℂ))
      (by simp) (by simp)
    change ‖(logPoleSum δ w c ((x + t : ℝ) : ℂ)).im‖ ≤ _
    rw [Complex.ofReal_add, logPoleSum_translate]
    exact (Complex.abs_im_le_norm _).trans (by simpa [mul_assoc, hwN] using hnorm)
  obtain ⟨hei, hev⟩ := cutoff_error_bound he hL
    (fun t ht => by
      change (g (x - t) - g (x + t)) / t = 0
      have hleft : q (x - t) = 1 := hq1 _ (by rw [show x - t - x = -t by ring, abs_neg, abs_of_pos ht.1]; exact ht.2)
      have hright : q (x + t) = 1 := hq1 _ (by rw [show x + t - x = t by ring, abs_of_pos ht.1]; exact ht.2)
      simp [g, hleft, hright])
    (fun t ht => by
      change ‖(g (x - t) - g (x + t)) / t‖ ≤ _
      rw [norm_div, Real.norm_of_nonneg ht.le]
      apply div_le_div_of_nonneg_right _ ht.le
      refine (norm_sub_le _ _).trans ?_
      have h1 := (hge (x - t)).trans (logPoleSum_im_bound hδ hw c ((x - t : ℝ) : ℂ) (by simp)).le
      have h2 := (hge (x + t)).trans (logPoleSum_im_bound hδ hw c ((x + t : ℝ) : ℂ) (by simp)).le
      linarith)
    (fun t ht => by
      have ht' : 0 < t := by linarith
      have h1 := (hge (x - t)).trans (by
        simpa [abs_of_pos ht', sub_eq_add_neg] using hB (-t) (by simpa [abs_of_pos ht'] using ht))
      have h2 := (hge (x + t)).trans (by simpa [abs_of_pos ht'] using hB t (by simpa [abs_of_pos ht'] using ht))
      change ‖(g (x - t) - g (x + t)) / t‖ ≤ _
      rw [norm_div, Real.norm_of_nonneg ht'.le]
      calc
        _ ≤ (3 * L / t + 3 * L / t) / t :=
          div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h1 h2)) ht'.le
        _ ≤ _ := by field_simp [ht'.ne']; nlinarith)
  have hEq : pairedDifference f x = pairedDifference A x + e := by
    funext t
    change _ = _ + pairedDifference g x t
    unfold pairedDifference
    dsimp [f, g]
    ring
  have hr := hilbert_logPoleSum hδ hw c x
  have haeq : pairedDifference A x = fun (t : ℝ) =>
      ((logPoleSum δ w c ((x : ℂ) - (t : ℂ))).im - (logPoleSum δ w c ((x : ℂ) + (t : ℂ))).im) / t := by
    funext t
    simp [pairedDifference, A]
  have hir : IntegrableOn (pairedDifference A x) (Ioi 0) := by
    rw [haeq]
    exact hr.1
  have hvr : (∫ t in Ioi (0 : ℝ), pairedDifference A x t) =
      -Real.pi * (logPoleSum δ w c (x : ℂ)).re := by
    rw [haeq]
    exact hr.2
  change IntegrableOn (pairedDifference f x) (Ioi 0) ∧ _
  rw [hEq]
  refine ⟨hir.add hei, ?_⟩
  rw [show (∫ t in Ioi (0 : ℝ), (pairedDifference A x + e) t) =
    (∫ t in Ioi (0 : ℝ), pairedDifference A x t) + ∫ t in Ioi (0 : ℝ), e t from integral_add hir hei, hvr]
  rw [show -Real.pi * (logPoleSum δ w c (x : ℂ)).re + (∫ t in Ioi (0 : ℝ), e t) +
    Real.pi * (logPoleSum δ w c (x : ℂ)).re = (∫ t in Ioi (0 : ℝ), e t) by ring]
  exact hev


section

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]

/-- Reflection in the first coordinate pairs the two halves of a kernel integral. -/
lemma integral_prod_pair_first {g : ℝ × E → ℝ}
    (hg : Integrable g ((volume : Measure ℝ).prod μ))
    (hp : Integrable (fun p : ℝ × E => g p + g (-p.1, p.2))
      (((volume : Measure ℝ).restrict (Ioi 0)).prod μ)) :
    (∫ p, g p ∂((volume : Measure ℝ).prod μ)) =
      ∫ p, (g p + g (-p.1, p.2)) ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod μ) := by
  rw [integral_prod _ hg, integral_prod _ hp]
  let f (t : ℝ) := ∫ z, g (t, z) ∂μ
  have hfi : Integrable f := hg.integral_prod_left
  have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume :=
    ⟨continuous_neg.measurable, Measure.map_neg_eq_self _⟩
  have hfni : Integrable (fun t => f (-t)) :=
    hneg.integrable_comp_of_integrable hfi
  have hint : ∫ t in Ioi (0 : ℝ), (∫ z, (g (t, z) + g (-t, z)) ∂μ) =
      ∫ t in Ioi (0 : ℝ), f t + f (-t) := by
    apply integral_congr_ae
    have hsl := hg.prod_right_ae
    have hsl' : ∀ᵐ t : ℝ, Integrable (fun z => g (-t, z)) μ :=
      hneg.quasiMeasurePreserving.ae hsl
    filter_upwards [ae_restrict_of_ae hsl, ae_restrict_of_ae hsl'] with t ht ht'
    exact integral_add ht ht'
  rw [hint, integral_add hfi.integrableOn hfni.integrableOn, integral_comp_neg_Ioi, neg_zero,
    add_comm, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hfi.integrableOn hfi.integrableOn, Iic_union_Ioi, Measure.restrict_univ]

end


section RadialTruncation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

lemma paired_radial_truncation {u : ℝ → ℝ} {q : E → ℝ} (x : ℝ)
    (hu : Measurable u) (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ 1)
    (hi : IntegrableOn (pairedDifference u x) (Ioi 0))
    (htr : ∀ ε : ℝ, 0 < ε → IntegrableOn
      (fun p : ℝ × E => u (x - p.1) * transverseKernel p.1 p.2 * q p.2)
      {p | ε < p.1 ^ 2 + ‖p.2‖ ^ 2} ((volume : Measure ℝ).prod μ)) :
    Tendsto (fun ε : ℝ => ∫ p in {p : ℝ × E | ε < p.1 ^ 2 + ‖p.2‖ ^ 2},
        u (x - p.1) * transverseKernel p.1 p.2 * q p.2 ∂((volume : Measure ℝ).prod μ))
      (𝓝[>] 0)
      (𝓝 (∫ p : ℝ × E, (u (x - p.1) - u (x + p.1)) * transverseKernel p.1 p.2 * q p.2
        ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod μ))) := by
  let ν := ((volume : Measure ℝ).restrict (Ioi 0)).prod μ
  let ρ (p : ℝ × E) := p.1 ^ 2 + ‖p.2‖ ^ 2
  let g (p : ℝ × E) := (u (x - p.1) - u (x + p.1)) * transverseKernel p.1 p.2 * q p.2
  let f (p : ℝ × E) := u (x - p.1) * transverseKernel p.1 p.2 * q p.2
  have hg : Integrable g ν :=
    symmetric_kernel_integrable μ (by fun_prop) hq hb hi
  have hρ : Measurable ρ := by unfold ρ; fun_prop
  have hpos : ∀ᵐ p ∂ν, 0 < ρ p := by
    have h1 : ∀ᵐ p ∂ν, 0 < p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).restrict (Ioi 0))
        (ν := μ)).ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h1] with p hp
    dsimp [ρ]
    positivity
  refine (tendsto_integral_excluding_small_sets hg hρ hpos).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  let s := {p : ℝ × E | ε < ρ p}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hρ
  change (∫ p in s, g p ∂ν) = (∫ p in s, f p ∂((volume : Measure ℝ).prod μ))
  rw [← integral_indicator hs, ← integral_indicator hs]
  have hf : Integrable (s.indicator f) ((volume : Measure ℝ).prod μ) :=
    (integrable_indicator_iff hs).2 (htr ε hε)
  have he (p : ℝ × E) : s.indicator f p + s.indicator f (-p.1, p.2) = s.indicator g p := by
    have hr : ρ (-p.1, p.2) = ρ p := by simp [ρ]
    by_cases hp : p ∈ s
    · have hp' : (-p.1, p.2) ∈ s := by simpa only [s, mem_ofPred_eq, hr] using hp
      rw [indicator_of_mem hp, indicator_of_mem hp', indicator_of_mem hp]
      dsimp [f, g, transverseKernel]
      rw [sub_neg_eq_add, neg_sq]
      ring
    · have hp' : (-p.1, p.2) ∉ s := by simpa only [s, mem_ofPred_eq, hr] using hp
      simp [indicator_of_notMem hp, indicator_of_notMem hp']
  have hp : Integrable (fun p : ℝ × E => s.indicator f p + s.indicator f (-p.1, p.2)) ν :=
    (hg.indicator hs).congr (ae_of_all _ fun p => (he p).symm)
  rw [integral_prod_pair_first μ hf hp]
  exact integral_congr_ae (ae_of_all _ fun p => (he p).symm)

end RadialTruncation


section RadialIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] in
lemma integrable_radial_truncation {u : ℝ → ℝ} {q : E → ℝ} {x ε : ℝ}
    (hu : Measurable u) (hux : Integrable (fun a : ℝ => u (x - a) * a))
    (hq : Measurable q) (hqi : Integrable q μ) (hε : 0 < ε) :
    IntegrableOn (fun p : ℝ × E => u (x - p.1) * transverseKernel p.1 p.2 * q p.2)
      {p | ε < p.1 ^ 2 + ‖p.2‖ ^ 2} ((volume : Measure ℝ).prod μ) := by
  let s := {p : ℝ × E | ε < p.1 ^ 2 + ‖p.2‖ ^ 2}
  have hs : MeasurableSet s := by
    apply measurableSet_lt measurable_const
    fun_prop
  let k := -(Module.finrank ℝ E + 2 : ℝ) / 2
  have hk : k ≤ 0 := by
    dsimp [k]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have hg := (hux.norm.mul_prod hqi.norm).const_mul (ε ^ k)
  apply hg.integrableOn.mono'
  · apply Measurable.aestronglyMeasurable
    unfold transverseKernel
    fun_prop
  · apply (ae_restrict_iff' hs).mpr
    filter_upwards with p (hp : p ∈ s)
    have hK : (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ k ≤ ε ^ k :=
      Real.rpow_le_rpow_of_nonpos hε hp.le hk
    unfold transverseKernel
    change ‖u (x - p.1) * (p.1 * (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ k) * q p.2‖ ≤
      ε ^ k * (‖u (x - p.1) * p.1‖ * ‖q p.2‖)
    rw [norm_mul, ← mul_assoc, norm_mul (u (x - p.1) * p.1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc
      _ ≤ ‖u (x - p.1) * p.1‖ * (ε ^ k) * ‖q p.2‖ := by gcongr
      _ = _ := by ring

lemma integral_symmetric_kernel_unweighted {d : ℝ → ℝ} (hd : Measurable d)
    (hi : IntegrableOn (fun a : ℝ => d a / a) (Ioi 0)) :
    (∫ p : ℝ × E, d p.1 * transverseKernel p.1 p.2
      ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod μ)) =
      transverseConstant μ * ∫ a in Ioi (0 : ℝ), d a / a := by
  have hg := symmetric_kernel_integrable μ hd (q := fun _ => 1) measurable_const (by simp) hi
  simp only [mul_one] at hg
  rw [integral_prod _ hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with a ha
  rw [integral_const_mul]
  change d a * (∫ z : E, a * (a ^ 2 + ‖z‖ ^ 2) ^ (-(Module.finrank ℝ E + 2 : ℝ) / 2) ∂μ) = _
  rw [transverse_integral μ ha]
  ring

end RadialIntegrability


section TransverseCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] in
private lemma transverseKernel_le_of_one_le_norm {a : ℝ} (ha : 0 < a)
    (z : E) (hz : 1 ≤ ‖z‖) :
    transverseKernel a z ≤
      a * (2 : ℝ) ^ ((Module.finrank ℝ E + 2 : ℝ) / 2) * transverseProfile z := by
  let k := -(Module.finrank ℝ E + 2 : ℝ) / 2
  have hk : k ≤ 0 := by
    dsimp [k]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have hL : (1 + ‖z‖ ^ 2) / 2 ≤ a ^ 2 + ‖z‖ ^ 2 := by nlinarith
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + ‖z‖ ^ 2) / 2) hL hk
  have hkneg : -k = (Module.finrank ℝ E + 2 : ℝ) / 2 := by dsimp [k]; ring
  rw [← hkneg]
  change a * (a ^ 2 + ‖z‖ ^ 2) ^ k ≤ a * (2 : ℝ) ^ (-k) * (1 + ‖z‖ ^ 2) ^ k
  refine (mul_le_mul_of_nonneg_left hpow ha.le).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
  ring

lemma transverse_cutoff_error {d : ℝ → ℝ} {q : E → ℝ}
    (hb : ∀ z, ‖q z - 1‖ ≤ 1)
    (h1 : ∀ z, ‖z‖ < 1 → q z = 1)
    (ha : IntegrableOn (fun a : ℝ => ‖d a‖ * a) (Ioi 0)) :
    ‖∫ p : ℝ × E, d p.1 * transverseKernel p.1 p.2 * (q p.2 - 1)
      ∂(((volume : Measure ℝ).restrict (Ioi 0)).prod μ)‖ ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E + 2 : ℝ) / 2) *
        (∫ a in Ioi (0 : ℝ), ‖d a‖ * a) * transverseConstant μ := by
  let K := (2 : ℝ) ^ ((Module.finrank ℝ E + 2 : ℝ) / 2)
  have hK : 0 ≤ K := by positivity
  let ν := ((volume : Measure ℝ).restrict (Ioi 0)).prod μ
  let b (p : ℝ × E) := K * ((‖d p.1‖ * p.1) * transverseProfile p.2)
  let e (p : ℝ × E) := d p.1 * transverseKernel p.1 p.2 * (q p.2 - 1)
  have ht : Integrable (transverseProfile : E → ℝ) μ :=
    integrable_rpow_neg_one_add_norm_sq (μ := μ) (r := (Module.finrank ℝ E : ℝ) + 2) (by linarith)
  have hbi : Integrable b ν := (ha.mul_prod ht).const_mul K
  change ‖∫ p, e p ∂ν‖ ≤ K * (∫ a in Ioi (0 : ℝ), ‖d a‖ * a) * transverseConstant μ
  refine (norm_integral_le_of_norm_le hbi ?_).trans_eq ?_
  · have ha' : ∀ᵐ p ∂ν, 0 < p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).restrict (Ioi 0))
        (ν := μ)).ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ha'] with p hp
    have ht' : 0 ≤ transverseProfile p.2 := by unfold transverseProfile; positivity
    by_cases hp' : ‖p.2‖ < 1
    · simp [e, h1 _ hp', b]
      positivity
    · change ‖d p.1 * transverseKernel p.1 p.2 * (q p.2 - 1)‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (transverseKernel_nonneg hp.le _)]
      refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (transverseKernel_nonneg hp.le _))
        (hb _)).trans ?_
      have h := mul_le_mul_of_nonneg_left (transverseKernel_le_of_one_le_norm hp _ (le_of_not_gt hp'))
        (norm_nonneg (d p.1))
      exact h.trans_eq (by dsimp [b, K]; ring)
  · change (∫ p : ℝ × E, K * ((‖d p.1‖ * p.1) * transverseProfile p.2) ∂ν) = _
    rw [integral_const_mul]
    unfold ν
    rw [integral_prod_mul (fun a : ℝ => ‖d a‖ * a) (transverseProfile : E → ℝ), transverseConstant]
    ring

end TransverseCutoff


section FirstComponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- With a transverse cutoff equal to one near the evaluation point, the
first Riesz component agrees with the Hilbert transform up to the cutoff error. -/
lemma first_component_close_to_hilbert {u : ℝ → ℝ} {q : E → ℝ} (x : ℝ)
    (hu : Measurable u) (hux : Integrable (fun a : ℝ => u (x - a) * a))
    (hq : Measurable q) (hqi : Integrable q μ) (hb : ∀ z, q z ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ z, ‖z‖ < 1 → q z = 1)
    (hi : IntegrableOn (pairedDifference u x) (Ioi 0))
    (ha : IntegrableOn (fun a : ℝ => ‖u (x - a) - u (x + a)‖ * a) (Ioi 0)) :
    ∃ R : ℝ,
      Tendsto (fun ε : ℝ => ∫ p in {p : ℝ × E | ε < p.1 ^ 2 + ‖p.2‖ ^ 2},
        u (x - p.1) * transverseKernel p.1 p.2 * q p.2 ∂((volume : Measure ℝ).prod μ))
        (𝓝[>] 0) (𝓝 R) ∧
      ‖R - transverseConstant μ * ∫ a in Ioi (0 : ℝ), pairedDifference u x a‖ ≤
        (2 : ℝ) ^ ((Module.finrank ℝ E + 2 : ℝ) / 2) *
          (∫ a in Ioi (0 : ℝ), ‖u (x - a) - u (x + a)‖ * a) * transverseConstant μ := by
  let d (a : ℝ) := u (x - a) - u (x + a)
  let ν := ((volume : Measure ℝ).restrict (Ioi 0)).prod μ
  let g (p : ℝ × E) := d p.1 * transverseKernel p.1 p.2 * q p.2
  let f (p : ℝ × E) := d p.1 * transverseKernel p.1 p.2
  let e (p : ℝ × E) := d p.1 * transverseKernel p.1 p.2 * (q p.2 - 1)
  have hq1 : ∀ z, ‖q z‖ ≤ 1 := fun z => by
    rw [Real.norm_of_nonneg (hb z).1]
    exact (hb z).2
  refine ⟨∫ p, g p ∂ν, paired_radial_truncation μ x hu hq hq1 hi
    (fun _ hε => integrable_radial_truncation μ hu hux hq hqi hε), ?_⟩
  have hd : Measurable d := by unfold d; fun_prop
  have hg : Integrable g ν := symmetric_kernel_integrable μ hd hq hq1 hi
  have hf : Integrable f ν := by
    simpa [f] using symmetric_kernel_integrable μ hd (q := fun _ => 1) measurable_const (by simp) hi
  have he : g - f = e := by
    funext p
    change g p - f p = e p
    dsimp [g, f, e]
    ring
  have hv : (∫ p, f p ∂ν) = transverseConstant μ * ∫ a in Ioi (0 : ℝ), pairedDifference u x a :=
    integral_symmetric_kernel_unweighted μ hd hi
  rw [← hv, ← integral_sub hg hf,
    show (fun p => g p - f p) = e from he]
  exact transverse_cutoff_error μ (fun z => abs_le.mpr ⟨by linarith [(hb z).1],
    by linarith [(hb z).2]⟩) h1 ha

end FirstComponent


section ProductInput

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

noncomputable def transverseInputCutoff (z : E) : ℝ := max 0 (min 1 (3 - ‖z‖))

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma transverseInputCutoff_range (z : E) : transverseInputCutoff z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma transverseInputCutoff_one {x z : E} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ < 1) :
    transverseInputCutoff (x - z) = 1 := by
  have hn := norm_sub_le x z
  unfold transverseInputCutoff
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

lemma transverseInputCutoff_shift_integrable (x : E) :
    Integrable (fun z : E => transverseInputCutoff (x - z)) μ := by
  refine Continuous.integrable_of_hasCompactSupport (by unfold transverseInputCutoff; fun_prop) ?_
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x 3)
  intro z hz
  by_contra h
  have h' : 3 ≤ ‖x - z‖ := by
    have h'' : 3 < dist z x := by simpa [Metric.mem_closedBall] using h
    rw [dist_comm, dist_eq_norm] at h''
    exact h''.le
  apply hz
  unfold transverseInputCutoff
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

end ProductInput



open MeasureTheory Set
open scoped NNReal ENNReal

open Classical in
lemma grid_count_le {n : ℕ} {b s x R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) :
    (((Finset.univ.filter (fun j : Fin n => |b + s * (j : ℝ) - x| ≤ R)).card : ℕ) : ℝ)
      ≤ 1 + 2 * R / s := by
  let S := Finset.univ.filter (fun j : Fin n => |b + s * (j : ℝ) - x| ≤ R)
  change (S.card : ℝ) ≤ _
  by_cases hS : S.Nonempty
  · let lo := S.min' hS
    let hi := S.max' hS
    have h_lo : lo ∈ S := Finset.min'_mem S hS
    have h_hi : hi ∈ S := Finset.max'_mem S hS
    have hcard : S.card ≤ (Finset.Icc lo hi).card := by
      apply Finset.card_le_card
      intro j hj
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hspan : s * ((hi : ℝ) - (lo : ℝ)) ≤ 2 * R := by
      have h1 := (abs_le.mp (Finset.mem_filter.mp h_lo).2).1
      have h2 := (abs_le.mp (Finset.mem_filter.mp h_hi).2).2
      linarith
    have hlh : lo ≤ hi := Finset.min'_le _ _ h_hi
    rw [Fin.card_Icc] at hcard
    have hnat : S.card + lo.val ≤ hi.val + 1 := by
      change lo.val ≤ hi.val at hlh
      omega
    have hreal : (S.card : ℝ) + (lo : ℝ) ≤ (hi : ℝ) + 1 := by exact_mod_cast hnat
    linarith [(le_div_iff₀ hs).2 (mul_comm s _ ▸ hspan)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity


noncomputable def gridIntervals (n : ℕ) (b s δ : ℝ) : Set ℝ :=
  ⋃ j : Fin n, Icc (b + s * (j : ℝ) - δ) (b + s * (j : ℝ) + δ)

lemma gridIntervals_measurable (n : ℕ) (b s δ : ℝ) : MeasurableSet (gridIntervals n b s δ) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc

lemma gridIntervals_volume {n : ℕ} {b s δ : ℝ} (hδ : 0 ≤ δ) (hsep : 2 * δ < s) :
    volume.real (gridIntervals n b s δ) = (n : ℝ) * (2 * δ) := by
  unfold gridIntervals
  rw [measureReal_iUnion_fintype (h' := fun _ => measure_Icc_lt_top.ne)]
  · have hv (a : ℝ) : volume.real (Icc (a - δ) (a + δ)) = 2 * δ := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    simp [hv]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyI hyJ
    rcases hyI with ⟨hyI1, hyI2⟩
    rcases hyJ with ⟨hyJ1, hyJ2⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have hn : i.val + 1 ≤ j.val := Nat.succ_le_of_lt h
      have hs : 0 ≤ s := by linarith
      have hn' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hn
      nlinarith [mul_nonneg hs (show 0 ≤ (j : ℝ) - (i : ℝ) - 1 by linarith)]
    · have hn : j.val + 1 ≤ i.val := Nat.succ_le_of_lt h
      have hs : 0 ≤ s := by linarith
      have hn' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hn
      nlinarith [mul_nonneg hs (show 0 ≤ (i : ℝ) - (j : ℝ) - 1 by linarith)]
  · exact fun _ => measurableSet_Icc

open Classical in
lemma gridIntervals_inter_ball_bound {n : ℕ} {b s δ x r : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) (hr : 0 ≤ r) :
    volume.real (gridIntervals n b s δ ∩ Metric.ball x r) ≤
      (1 + 2 * (r + δ) / s) * min (2 * r) (2 * δ) := by
  let centers (j : Fin n) := b + s * (j : ℝ)
  let intervals (j : Fin n) := Icc (centers j - δ) (centers j + δ)
  let S := Finset.univ.filter (fun j : Fin n => |centers j - x| ≤ r + δ)
  have he : gridIntervals n b s δ ∩ Metric.ball x r =
      ⋃ j ∈ S, intervals j ∩ Metric.ball x r := by
    ext p
    simp only [gridIntervals, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨j, hj⟩, hp⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj, hp⟩
      have h1 : |centers j - p| ≤ δ := by
        change p ∈ intervals j at hj
        rw [abs_le]
        constructor <;> linarith [hj.1, hj.2]
      have h2 : |p - x| ≤ r := (show |p - x| < r from
        by simpa [Metric.mem_ball, Real.dist_eq] using hp).le
      exact (abs_sub_le (centers j) p x).trans (by linarith)
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨⟨j, h1⟩, h2⟩
  rw [he]
  have hterm (j : Fin n) :
      volume.real (intervals j ∩ Metric.ball x r) ≤ min (2 * r) (2 * δ) := by
    rw [le_min_iff]
    constructor
    · have hh := measureReal_mono (μ := (volume : Measure ℝ)) (s₁ := intervals j ∩ Metric.ball x r)
        (s₂ := Icc (x - r) (x + r)) (fun p hp => by
          have hh : |p - x| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hp.2
          exact ⟨by linarith [(abs_lt.mp hh).1], by linarith [(abs_lt.mp hh).2]⟩) measure_Icc_lt_top.ne
      rw [Real.volume_real_Icc_of_le (by linarith)] at hh
      linarith
    · have hh := measureReal_mono (μ := (volume : Measure ℝ))
        (s₁ := intervals j ∩ Metric.ball x r) inter_subset_left
        (measure_Icc_lt_top.ne : volume (intervals j) ≠ ∞)
      rw [show intervals j = Icc (centers j - δ) (centers j + δ) from rfl,
        Real.volume_real_Icc_of_le (by linarith)] at hh
      linarith
  calc
    _ ≤ ∑ j ∈ S, volume.real (intervals j ∩ Metric.ball x r) :=
      measureReal_biUnion_finset_le S _
    _ ≤ ∑ _j ∈ S, min (2 * r) (2 * δ) := Finset.sum_le_sum (fun j _ => hterm j)
    _ = (S.card : ℝ) * min (2 * r) (2 * δ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (grid_count_le hs (by linarith)) (by positivity)


lemma grid_normalized_ball_bound {n : ℕ} {b L s δ α x r : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hδ : 0 < δ) (hs : 2 * δ < s)
    (hspacing : (n : ℝ) * s = L / 3) (hδscale : (δ / L) ^ α = 100 ^ (-α) / (n : ℝ))
    (hα : 0 < α) (hα' : α < 1) (hr : 0 ≤ r) :
    volume.real (gridIntervals n b s δ ∩ Metric.ball x r) / ((n : ℝ) * (2 * δ)) ≤
      500 * (r / L) ^ α := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs' : 0 < s := by linarith
  have hδn : 0 < (n : ℝ) * (2 * δ) := by positivity
  have hv := gridIntervals_inter_ball_bound (n := n) (b := b) (x := x) hδ.le hs' hr
  have hrpow : 0 ≤ (r / L) ^ α := Real.rpow_nonneg (by positivity) _
  have hc100 : 100 ^ α ≤ (100 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (100 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hα'.le
  have hrel : (n : ℝ)⁻¹ ≤ 100 * (δ / L) ^ α := by
    rw [hδscale, Real.rpow_neg (by norm_num : 0 ≤ (100 : ℝ)), inv_eq_one_div]
    calc
      _ = 100 ^ α * ((100 ^ α)⁻¹ / (n : ℝ)) := by
        rw [← mul_div_assoc, mul_inv_cancel₀ (by positivity), one_div]
      _ ≤ _ := by gcongr
  by_cases hrl : L ≤ r
  · have hm := measureReal_mono (μ := (volume : Measure ℝ))
      (s₁ := gridIntervals n b s δ ∩ Metric.ball x r) inter_subset_left
      (by
        simp only [gridIntervals]
        exact (measure_iUnion_fintype_le volume _ |>.trans_lt
          (ENNReal.sum_lt_top.mpr fun _ _ => measure_Icc_lt_top)).ne)
    rw [gridIntervals_volume hδ.le hs] at hm
    have hμ : volume.real (gridIntervals n b s δ ∩ Metric.ball x r) /
        ((n : ℝ) * (2 * δ)) ≤ 1 := (div_le_one hδn).mpr hm
    have h1 : 1 ≤ (r / L) ^ α := Real.one_le_rpow ((le_div_iff₀ hL).mpr (by simpa using hrl)) hα.le
    linarith
  · have hrL : r / L ≤ 1 := (div_le_one hL).mpr (le_of_not_ge hrl)
    by_cases hrδ : r ≤ δ
    · rw [min_eq_left (by linarith)] at hv
      have hbound : 1 + 2 * (r + δ) / s ≤ 3 := by
        have hh := (div_le_iff₀ hs').2 (show 2 * (r + δ) ≤ 2 * s by linarith)
        linarith
      have hpow : r / δ ≤ (r / δ) ^ α := by
        nth_rw 1 [← Real.rpow_one (r / δ)]
        exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) ((div_le_one hδ).2 hrδ) hα.le hα'.le
      have hscale : (r / δ) ^ α * (δ / L) ^ α = (r / L) ^ α := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
      calc
        _ ≤ (3 * (2 * r)) / ((n : ℝ) * (2 * δ)) := by
          apply div_le_div_of_nonneg_right _ hδn.le
          exact hv.trans (mul_le_mul_of_nonneg_right hbound (by positivity))
        _ = 3 * ((n : ℝ)⁻¹ * (r / δ)) := by field_simp
        _ ≤ 3 * ((100 * (δ / L) ^ α) * (r / δ) ^ α) := by gcongr
        _ ≤ _ := by
          rw [show 3 * (100 * (δ / L) ^ α * (r / δ) ^ α) =
            300 * ((r / δ) ^ α * (δ / L) ^ α) by ring, hscale]
          linarith
    · have hδr : δ ≤ r := le_of_not_ge hrδ
      rw [min_eq_right (by linarith)] at hv
      have hμ : volume.real (gridIntervals n b s δ ∩ Metric.ball x r) /
          ((n : ℝ) * (2 * δ)) ≤ (1 + 2 * (r + δ) / s) / (n : ℝ) := by
        calc
          _ ≤ ((1 + 2 * (r + δ) / s) * (2 * δ)) / ((n : ℝ) * (2 * δ)) :=
            div_le_div_of_nonneg_right hv hδn.le
          _ = _ := by field_simp
      by_cases hrs : r ≤ s
      · have hbound : 1 + 2 * (r + δ) / s ≤ 5 := by
          have hh := (div_le_iff₀ hs').2 (show 2 * (r + δ) ≤ 4 * s by linarith)
          linarith
        have hmono : (δ / L) ^ α ≤ (r / L) ^ α :=
          Real.rpow_le_rpow (by positivity) (by gcongr) hα.le
        calc
          _ ≤ 5 / (n : ℝ) := hμ.trans (div_le_div_of_nonneg_right hbound hn'.le)
          _ = 5 * (n : ℝ)⁻¹ := div_eq_mul_inv _ _
          _ ≤ 5 * (100 * (δ / L) ^ α) := by gcongr
          _ ≤ _ := by linarith
      · have hsr : s ≤ r := le_of_not_ge hrs
        have hbound : 1 + 2 * (r + δ) / s ≤ 5 * r / s := by
          apply (le_div_iff₀ hs').2
          have h : (2 * (r + δ) / s) * s = 2 * (r + δ) := div_mul_cancel₀ _ hs'.ne'
          rw [add_mul, one_mul, h]
          linarith
        have hden : (5 * r / s) / (n : ℝ) = 15 * (r / L) := by
          rw [div_div, mul_comm s, hspacing]
          ring
        have hpow : r / L ≤ (r / L) ^ α := by
          nth_rw 1 [← Real.rpow_one (r / L)]
          exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) hrL hα.le hα'.le
        calc
          _ ≤ (5 * r / s) / (n : ℝ) := hμ.trans (div_le_div_of_nonneg_right hbound hn'.le)
          _ = _ := hden
          _ ≤ _ := by linarith


lemma exists_grid_scales {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (hα' : α < 1) (T : ℝ) :
    ∃ (n : ℕ) (s δ w : ℝ), 0 < n ∧ 0 < δ ∧ 0 < w ∧ 2 * δ < s ∧
      (n : ℝ) * s = L / 3 ∧ (δ / L) ^ α = 100 ^ (-α) / (n : ℝ) ∧
      (n : ℝ) * w = L ∧ δ ≤ L / 100 ∧ T < Real.log (1 + w / (2 * δ)) := by
  have hAI : 1 < α⁻¹ := (one_lt_inv₀ hα).mpr hα'
  have hT : ∀ᶠ n : ℕ in Filter.atTop, Real.exp T < (n : ℝ) ^ (α⁻¹ - 1) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hAI)).comp
      (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)).eventually_gt_atTop _
  obtain ⟨n, hn, hnT⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and hT).exists
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let s := L / (3 * (n : ℝ))
  let δ := L * (n : ℝ) ^ (-α⁻¹) / 100
  let w := L / (n : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hδn : (n : ℝ) * δ ≤ L / 100 := by
    dsimp [δ]
    have hbase : (n : ℝ) ^ (-α⁻¹) ≤ (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (show -α⁻¹ ≤ -1 by linarith)
    calc
      _ ≤ (n : ℝ) * (L * (n : ℝ)⁻¹ / 100) := by gcongr
      _ = _ := by field_simp
  refine ⟨n, s, δ, w, hn, hδ, hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [s]
    apply (lt_div_iff₀ (show 0 < 3 * (n : ℝ) by positivity)).2
    nlinarith
  · dsimp [s]
    field_simp
  · have hδL : δ / L = (100 : ℝ)⁻¹ * (n : ℝ) ^ (-α⁻¹) := by
      dsimp [δ]
      field_simp
    rw [hδL, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_neg_one,
      ← Real.rpow_mul (by norm_num : 0 ≤ (100 : ℝ)), ← Real.rpow_mul hn'.le]
    rw [show (-1 : ℝ) * α = -α by ring,
      show -α⁻¹ * α = -1 by field_simp, Real.rpow_neg_one, div_eq_mul_inv]
  · dsimp [w]
    field_simp
  · exact (le_mul_of_one_le_left hδ.le hn1).trans hδn
  · have hwδ : w / (2 * δ) = 50 * (n : ℝ) ^ (α⁻¹ - 1) := by
      dsimp [w, δ]
      rw [Real.rpow_neg hn'.le, Real.rpow_sub hn']
      rw [Real.rpow_one]
      have hnpos : 0 < (n : ℝ) ^ α⁻¹ := by positivity
      field_simp
      norm_num
    rw [hwδ]
    apply (Real.lt_log_iff_exp_lt (by positivity)).2
    nlinarith [Real.rpow_nonneg hn'.le (α⁻¹ - 1)]


noncomputable def gridMeasure (n : ℕ) (b s δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (((n : ℝ) * (2 * δ))⁻¹) • volume.restrict (gridIntervals n b s δ)

lemma gridIntervals_volume_finite (n : ℕ) (b s δ : ℝ) :
    volume (gridIntervals n b s δ) < ∞ :=
  (measure_iUnion_fintype_le volume _).trans_lt
    (ENNReal.sum_lt_top.mpr fun _ _ => measure_Icc_lt_top)

lemma gridMeasure_self {n : ℕ} {b s δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hsep : 2 * δ < s) : gridMeasure n b s δ (gridIntervals n b s δ) = 1 := by
  rw [gridMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (gridIntervals_measurable ..),
    inter_self]
  have hv : volume (gridIntervals n b s δ) =
      ENNReal.ofReal ((n : ℝ) * (2 * δ)) := by
    rw [← gridIntervals_volume hδ.le hsep, Measure.real, ENNReal.ofReal_toReal
      (gridIntervals_volume_finite ..).ne]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [hv, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma gridMeasure_ball {n : ℕ} {b L s δ α x r : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hδ : 0 < δ) (hs : 2 * δ < s)
    (hspacing : (n : ℝ) * s = L / 3) (hδscale : (δ / L) ^ α = 100 ^ (-α) / (n : ℝ))
    (hα : 0 < α) (hα' : α < 1) (hr : 0 ≤ r) :
    gridMeasure n b s δ (Metric.ball x r) ≤ ENNReal.ofReal (500 * (r / L) ^ α) := by
  rw [gridMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_comm]
  have ht : volume (gridIntervals n b s δ ∩ Metric.ball x r) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt (gridIntervals_volume_finite ..)).ne
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul (by positivity), ← div_eq_inv_mul]
  exact ENNReal.ofReal_le_ofReal (grid_normalized_ball_bound hn hL hδ hs hspacing hδscale hα hα' hr)


lemma gridIntervals_subset_middle {n : ℕ} {b L s δ : ℝ}
    (hL : 0 < L) (hs : 0 ≤ s) (hδ : δ ≤ L / 100)
    (hspacing : (n : ℝ) * s = L / 3) :
    gridIntervals n (b + L / 3) s δ ⊆ Icc (b + L / 4) (b + 3 * L / 4) := by
  intro x hx
  rcases mem_iUnion.mp hx with ⟨j, hj⟩
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast j.isLt.le
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have h1 : 0 ≤ s * (j : ℝ) := by positivity
  have h2 : s * (j : ℝ) ≤ L / 3 := by
    calc
      _ ≤ s * n := mul_le_mul_of_nonneg_left hj' hs
      _ = _ := by simpa [mul_comm] using hspacing
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩


open MeasureTheory Set Filter
open scoped Topology

lemma measurable_paired_difference_away_bound {u : ℝ → ℝ} (hu : Measurable u)
    {x L B : ℝ} (hx : |x| ≤ 1) (hL : 0 < L) (hB : 0 ≤ B)
    (hbound : ∀ y : ℝ, ‖u y‖ ≤ B)
    (hsupp : ∀ y : ℝ, 1 < |y| → u y = 0)
    (hgap : ∀ y : ℝ, |y - x| ≤ L → u y = 0) :
    let h (t : ℝ) := (u (x - t) - u (x + t)) / t
    IntegrableOn h (Ioi 0) ∧ ‖∫ t in Ioi (0 : ℝ), h t‖ ≤ 4 * B / L := by
  let h (t : ℝ) := (u (x - t) - u (x + t)) / t
  let g := (Ioc (0 : ℝ) 2).indicator (fun _ => 2 * B / L)
  have hgm : Integrable g := by
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact integrableOn_const measure_Ioc_lt_top.ne
  have hdom : ∀ t > 0, ‖h t‖ ≤ g t := by
    intro t ht
    by_cases h₂ : t ≤ 2
    · rw [show g t = 2 * B / L from indicator_of_mem (show t ∈ Ioc (0 : ℝ) 2 from ⟨ht, h₂⟩) _]
      by_cases h₁ : t ≤ L
      · have hl : u (x - t) = 0 :=
          hgap _ (by rw [show x - t - x = -t by ring, abs_neg, abs_of_pos ht]; exact h₁)
        have hr : u (x + t) = 0 :=
          hgap _ (by rw [show x + t - x = t by ring, abs_of_pos ht]; exact h₁)
        simp [h, hl, hr]
        positivity
      · dsimp [h]
        rw [abs_div, abs_of_pos ht]
        have hden : (2 * B) / t ≤ (2 * B) / L :=
          div_le_div_of_nonneg_left (by positivity) hL (le_of_not_ge h₁)
        exact (div_le_div_of_nonneg_right ((norm_sub_le (u (x - t)) (u (x + t))).trans
          (by linarith [hbound (x - t), hbound (x + t)])) ht.le).trans hden
    · have hl : 1 < |x - t| := by
        have hh := (abs_le.mp hx).2
        rw [abs_of_neg (by linarith)]
        linarith
      have hr : 1 < |x + t| := by
        have hh := (abs_le.mp hx).1
        rw [abs_of_pos (by linarith)]
        linarith
      simp [h, hsupp _ hl, hsupp _ hr, g, ht, h₂]
  have ha : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖h t‖ ≤ g t :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => hdom t ht)
  have hhm : Measurable h := by unfold h; fun_prop
  refine ⟨hgm.integrableOn.mono' hhm.aestronglyMeasurable ha, ?_⟩
  refine (norm_integral_le_of_norm_le hgm.integrableOn ha).trans
    ((setIntegral_le_integral hgm (ae_of_all _ fun t => indicator_nonneg (fun _ _ => by positivity) t)).trans_eq ?_)
  unfold g
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
  ring

lemma continuous_and_supported_tsum {f : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (hM : Summable M)
    (hf : ∀ n, Continuous (f n)) (hb : ∀ n x, ‖f n x‖ ≤ M n)
    {K : Set ℝ} (hK : IsCompact K) (hS : ∀ n x, x ∉ K → f n x = 0) :
    let u (x : ℝ) := ∑' n, f n x
    Continuous u ∧ HasCompactSupport u ∧ ∀ x, ‖u x‖ ≤ ∑' n, M n := by
  refine ⟨continuous_tsum hf hM hb, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    by_contra hn
    have hzero : (∑' n, f n x) = 0 := by simp [hS _ _ hn]
    exact hx hzero
  · intro x
    have hM' := hM.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hb n x)
    exact (norm_tsum_le_tsum_norm hM').trans (hM'.tsum_le_tsum (fun n => hb n x) hM)


noncomputable def intervalCutoff (b L x : ℝ) : ℝ :=
  max 0 (min 1 (8 / L * min (x - b) (b + L - x)))

lemma intervalCutoff_continuous (b L : ℝ) : Continuous (intervalCutoff b L) := by
  unfold intervalCutoff
  fun_prop

lemma intervalCutoff_range (b L x : ℝ) : intervalCutoff b L x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma intervalCutoff_zero {b L x : ℝ} (hL : 0 < L) (hx : x ∉ Icc b (b + L)) :
    intervalCutoff b L x = 0 := by
  apply max_eq_left
  apply (min_le_right _ _).trans
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  by_cases hx' : x < b
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by
      have hx'' : b + L < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hx', h⟩
      linarith)

lemma intervalCutoff_one {b L x y : ℝ} (hL : 0 < L) (hx : x ∈ Icc (b + L / 4) (b + 3 * L / 4))
    (hy : |y - x| ≤ L / 8) :
    intervalCutoff b L y = 1 := by
  have h1 : L / 8 ≤ min (y - b) (b + L - y) := by
    rw [le_min_iff]
    constructor <;> linarith [hx.1, hx.2, (abs_le.mp hy).1, (abs_le.mp hy).2]
  rw [intervalCutoff, min_eq_left, max_eq_right (by norm_num)]
  calc
    1 = (8 / L) * (L / 8) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

noncomputable def blockBase (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

lemma blockBase_pos (n : ℕ) : 0 < blockBase n := by unfold blockBase; positivity

lemma lower_block_end {n m : ℕ} (h : n < m) :
    blockBase m + blockBase m / 4 ≤ 5 * blockBase n / 8 := by
  have hpow : blockBase m ≤ blockBase n * (1 / 2) := by
    unfold blockBase
    rw [← pow_succ]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

lemma block_away_from_others {n m : ℕ} (hm : m ≠ n) {x y : ℝ}
    (hx : x ∈ Icc (blockBase n) (blockBase n + blockBase n / 4))
    (hy : |y - x| ≤ blockBase n / 4) :
    y ∉ Icc (blockBase m) (blockBase m + blockBase m / 4) := by
  intro hy'
  rcases lt_or_gt_of_ne hm with h | h
  · have he := lower_block_end h
    have hm' := blockBase_pos m
    have hn := blockBase_pos n
    linarith [hx.2, hy'.1, (abs_le.mp hy).2]
  · have he := lower_block_end h
    have hn := blockBase_pos n
    linarith [hx.1, hy'.2, (abs_le.mp hy).1]


lemma block_series {f : ℕ → ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ n, Continuous (f n)) (hb : ∀ n x, ‖f n x‖ ≤ M)
    (hs : ∀ n x, x ∉ Icc (blockBase n) (blockBase n + blockBase n / 4) → f n x = 0) :
    ∃ u : ℝ → ℝ, Continuous u ∧ HasCompactSupport u ∧ (∀ x, ‖u x‖ ≤ M) ∧
      (∀ x, 1 < |x| → u x = 0) ∧
      ∀ (n : ℕ) (x y : ℝ), x ∈ Icc (blockBase n) (blockBase n + blockBase n / 4) →
        |y - x| ≤ blockBase n / 4 → u y = blockBase n * f n y := by
  let g (n : ℕ) (x : ℝ) := blockBase n * f n x
  let u (x : ℝ) := ∑' n, g n x
  have hbsum : HasSum blockBase 1 := by
    unfold blockBase
    convert! (hasSum_nat_add_iff' 1).mpr
      (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1))
    norm_num
  have hcap (n : ℕ) : blockBase n ≤ 1 / 2 := by
    unfold blockBase
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)).trans_eq (pow_one _)
  have hsup (n : ℕ) (x : ℝ) (hx : x ∉ Icc (-1 : ℝ) 1) : g n x = 0 := by
    have hnx : x ∉ Icc (blockBase n) (blockBase n + blockBase n / 4) := by
      intro h
      exact hx ⟨by linarith [h.1, blockBase_pos n], by linarith [h.2, hcap n]⟩
    simp [g, hs n x hnx]
  have hsM : HasSum (fun n => blockBase n * M) M := by simpa using hbsum.mul_right M
  have hbound (n : ℕ) (x : ℝ) : ‖g n x‖ ≤ blockBase n * M := by
    rw [show g n x = blockBase n * f n x from rfl, norm_mul,
       Real.norm_of_nonneg (blockBase_pos n).le]
    exact mul_le_mul_of_nonneg_left (hb n x) (blockBase_pos n).le
  obtain ⟨hc, hcomp, hnorm⟩ := continuous_and_supported_tsum (f := g) hsM.summable
    (fun n => continuous_const.mul (hf n)) hbound isCompact_Icc hsup
  refine ⟨u, hc, hcomp, fun x => (hnorm x).trans_eq hsM.tsum_eq, ?_, ?_⟩
  · intro x hx
    have hm : x ∉ Icc (-1 : ℝ) 1 := fun hh => (not_le_of_gt hx) (abs_le.mpr hh)
    simp [u, hsup _ _ hm]
  · intro n x y hx hy
    unfold u
    rw [tsum_eq_single n (fun m hm => ?_)]
    simp [g, hs m y (block_away_from_others hm hx hy)]


lemma paired_weighted_integral_bound {u : ℝ → ℝ} (hu : Continuous u)
    {x M : ℝ} (hx : |x| ≤ 1) (hM : 0 ≤ M) (hb : ∀ y, ‖u y‖ ≤ M)
    (hs : ∀ y, 1 < |y| → u y = 0) :
    let d (a : ℝ) := ‖u (x - a) - u (x + a)‖ * a
    IntegrableOn d (Ioi 0) ∧ (∫ a in Ioi (0 : ℝ), d a) ≤ 8 * M := by
  let d (a : ℝ) := ‖u (x - a) - u (x + a)‖ * a
  let g := (Ioc (0 : ℝ) 2).indicator (fun _ => 4 * M)
  have hgi : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  have hdom : ∀ a > 0, ‖d a‖ ≤ g a := by
    intro a ha
    by_cases h₂ : a ≤ 2
    · rw [show g a = 4 * M from indicator_of_mem (show a ∈ Ioc (0 : ℝ) 2 from ⟨ha, h₂⟩) _]
      change ‖‖u (x - a) - u (x + a)‖ * a‖ ≤ 4 * M
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ (2 * M) * 2 := by
          apply mul_le_mul _ h₂ ha.le (by positivity)
          exact (norm_sub_le _ _).trans (by linarith [hb (x - a), hb (x + a)])
        _ = _ := by ring
    · have hn : 1 < |x - a| := by
        have h := (abs_le.mp hx).2
        rw [abs_of_neg (by linarith)]
        linarith
      have hp : 1 < |x + a| := by
        have h := (abs_le.mp hx).1
        rw [abs_of_pos (by linarith)]
        linarith
      simp [d, hs _ hn, hs _ hp, g, ha, h₂]
  have hdom' : ∀ᵐ a ∂volume.restrict (Ioi 0), ‖d a‖ ≤ g a :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun a ha => hdom a ha)
  have hd : Continuous d := by unfold d; fun_prop
  refine ⟨hgi.integrableOn.mono' hd.aestronglyMeasurable hdom', ?_⟩
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le hgi.integrableOn hdom').trans ?_)
  refine (setIntegral_le_integral hgi (ae_of_all _ fun a => indicator_nonneg (fun _ _ => by positivity) a)).trans_eq ?_
  unfold g
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
  ring

lemma prod_ball_mass_bound {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {K₁ K₂ : ℝ} {s₁ s₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hμ : ∀ x r, 0 ≤ r → μ (Metric.ball x r) ≤ ENNReal.ofReal (K₁ * r ^ s₁))
    (hν : ∀ y r, 0 ≤ r → ν (Metric.ball y r) ≤ ENNReal.ofReal (K₂ * r ^ s₂)) :
    ∀ p : X × Y, ∀ r : ℝ≥0, μ.prod ν (Metric.ball p r) ≤
      ENNReal.ofReal (K₁ * K₂) * (r : ℝ≥0∞) ^ (s₁ + s₂) := by
  rintro ⟨x, y⟩ r
  by_cases hr : r = 0
  · subst r
    simp
  rw [← ball_prod_same]
  calc
    _ ≤ μ (Metric.ball x (r : ℝ)) * ν (Metric.ball y (r : ℝ)) := Measure.prod_prod_le _ _
    _ ≤ ENNReal.ofReal (K₁ * (r : ℝ) ^ s₁) * ENNReal.ofReal (K₂ * (r : ℝ) ^ s₂) :=
      mul_le_mul' (hμ _ _ r.coe_nonneg) (hν _ _ r.coe_nonneg)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_coe_nnreal (p := r), ENNReal.ofReal_rpow_of_nonneg r.coe_nonneg
        (add_nonneg hs₁ hs₂), ← ENNReal.ofReal_mul (by positivity), Real.rpow_add (by exact_mod_cast pos_iff_ne_zero.mpr hr)]
      congr 1
      ring


open OMA.S_arxiv_1906_05541

private noncomputable def blockLength (m : ℕ) : ℝ := blockBase m / 4

private lemma blockLength_pos (m : ℕ) : 0 < blockLength m :=
  div_pos (blockBase_pos m) (by norm_num)

private noncomputable def choquetMassConstant (α : ℝ) (m : ℕ) : ℝ :=
  500 * (blockLength m) ^ (-α)

private lemma choquetMassConstant_pos (α : ℝ) (m : ℕ) : 0 < choquetMassConstant α m := by
  unfold choquetMassConstant
  positivity [blockLength_pos m]

private lemma blockBase_le_half (m : ℕ) : blockBase m ≤ 1 / 2 := by
  unfold blockBase
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos m)).trans_eq (pow_one _)

private noncomputable def logCutoffError : ℝ := (136 * Real.pi + 24) * Real.pi

private lemma block_with_large_hilbert {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (b L : ℝ) (hL : 0 < L) (T : ℝ) :
    ∃ (f : ℝ → ℝ) (S : Set ℝ) (μ : Measure ℝ),
      Continuous f ∧ (∀ y, ‖f y‖ ≤ Real.pi / 2) ∧
      (∀ y, y ∉ Icc b (b + L) → f y = 0) ∧
      S ⊆ Icc (b + L / 4) (b + 3 * L / 4) ∧ MeasurableSet S ∧ μ S = 1 ∧
      (∀ x r, 0 ≤ r → μ (Metric.ball x r) ≤ ENNReal.ofReal (500 * (r / L) ^ α)) ∧
      ∀ x ∈ S, IntegrableOn (pairedDifference f x) (Ioi 0) ∧
        (∫ t in Ioi (0 : ℝ), pairedDifference f x t) < -T := by
  let b' := b + L / 3
  obtain ⟨k, s, δ, w, hk, hδ, hw, hsep, hs, hscale, hwN, hδL, hlog⟩ :=
    exists_grid_scales hL hα hα' ((T + logCutoffError) / Real.pi)
  let c (j : Fin k) := b' + s * (j : ℝ)
  let A (y : ℝ) := (logPoleSum δ w c (y : ℂ)).im
  let f (y : ℝ) := intervalCutoff b L y * A y
  let S := gridIntervals k b' s δ
  have hs0 : 0 ≤ s := by linarith
  have hS : S ⊆ Icc (b + L / 4) (b + 3 * L / 4) :=
    gridIntervals_subset_middle hL hs0 hδL hs
  have hA : Continuous A := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact Complex.continuous_im.continuousAt.comp
      ((logPoleSum_differentiable hδ hw.le c (y : ℂ) (by simp)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)
  refine ⟨f, S, gridMeasure k b' s δ, (intervalCutoff_continuous b L).mul hA, ?_,
    fun y hy => by simp [f, intervalCutoff_zero hL hy],
    hS, gridIntervals_measurable .., gridMeasure_self hk hδ hsep,
    fun x r hr => gridMeasure_ball hk hL hδ hsep hs hscale hα hα' hr, ?_⟩
  · intro y
    rw [show f y = intervalCutoff b L y * A y from rfl, norm_mul,
      Real.norm_of_nonneg (intervalCutoff_range b L y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (intervalCutoff_range b L y).2).trans
      (logPoleSum_im_bound hδ hw.le c (y : ℂ) (by simp)).le
  · intro x hx
    have hx' := hS hx
    have hc : ∀ j, |c j - x| ≤ L := by
      intro j
      have hj0 : (0 : ℝ) ≤ j := by positivity
      have hj1 : (j : ℝ) ≤ k := by exact_mod_cast j.isLt.le
      have hcs : s * (j : ℝ) ≤ L / 3 := by
        rw [← hs, mul_comm (k : ℝ) s]
        exact mul_le_mul_of_nonneg_left hj1 hs0
      dsimp [c, b']
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith [hx'.2, mul_nonneg hs0 hj0]
      · linarith [hx'.1]
    obtain ⟨hi, he⟩ := pairedDifference_cutoff_logPoleSum hδ hw.le hL hwN hc
      (intervalCutoff_continuous b L).measurable (intervalCutoff_range b L)
      (fun _ hy => intervalCutoff_one hL hx' hy)
    refine ⟨hi, ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hj' : |x - c j| ≤ δ := abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hre := logPoleSum_re_bound hδ hw.le c j x hj'
    have hlt := (div_lt_iff₀ Real.pi_pos).mp (hlog.trans_le hre)
    change ‖(∫ t in Ioi (0 : ℝ), pairedDifference f x t) +
      Real.pi * (logPoleSum δ w c (x : ℂ)).re‖ ≤ logCutoffError at he
    have hle := (abs_le.mp he).2
    rw [mul_comm] at hlt
    linarith

private lemma combined_block_hilbert {f : ℕ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ m, Continuous (f m)) (hb : ∀ m x, ‖f m x‖ ≤ M)
    (hs : ∀ m x, x ∉ Icc (blockBase m) (blockBase m + blockLength m) → f m x = 0) :
    ∃ u : ℝ → ℝ, Continuous u ∧ HasCompactSupport u ∧ (∀ x, ‖u x‖ ≤ M) ∧
      (∀ x, 1 < |x| → u x = 0) ∧
      ∀ m x, x ∈ Icc (blockBase m) (blockBase m + blockLength m) →
        IntegrableOn (pairedDifference (f m) x) (Ioi 0) →
        IntegrableOn (pairedDifference u x) (Ioi 0) ∧
        (∫ t in Ioi (0 : ℝ), pairedDifference u x t) ≤
          blockBase m * (∫ t in Ioi (0 : ℝ), pairedDifference (f m) x t) +
            8 * M / blockLength m := by
  obtain ⟨u, hu, huc, hub, hus, heq⟩ := block_series hM hf hb hs
  refine ⟨u, hu, huc, hub, hus, ?_⟩
  intro m x hx hxint
  let e (y : ℝ) := u y - blockBase m * f m y
  have he : Continuous e := hu.sub (continuous_const.mul (hf m))
  have hh := blockBase_le_half m
  have hpos := blockBase_pos m
  have hL := blockLength_pos m
  have hxb : |x| ≤ 1 := by
    apply abs_le.mpr
    unfold blockLength at hx
    constructor <;> linarith [hx.1, hx.2]
  have heb (y : ℝ) : ‖e y‖ ≤ 2 * M := by
    calc
      _ ≤ ‖u y‖ + ‖blockBase m * f m y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hub y) (by
        rw [norm_mul, Real.norm_of_nonneg hpos.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hb m y))
      _ = _ := by ring
  have hes (y : ℝ) (hy : 1 < |y|) : e y = 0 := by
    have hnot : y ∉ Icc (blockBase m) (blockBase m + blockLength m) := by
      intro hmem
      unfold blockLength at hmem
      exact hy.not_ge (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
    simp [e, hus y hy, hs m y hnot]
  have heg (y : ℝ) (hy : |y - x| ≤ blockLength m) : e y = 0 := by
    simp [e, heq m x y hx hy]
  obtain ⟨hei, heB⟩ := measurable_paired_difference_away_bound he.measurable hxb hL
    (show 0 ≤ 2 * M by positivity) heb hes heg
  change IntegrableOn (pairedDifference e x) (Ioi 0) at hei
  change ‖(∫ t in Ioi (0 : ℝ), pairedDifference e x t)‖ ≤ _ at heB
  have hsplit : pairedDifference u x =
      fun t => blockBase m * pairedDifference (f m) x t + pairedDifference e x t := by
    funext t
    unfold pairedDifference e
    ring
  rw [hsplit]
  refine ⟨(hxint.const_mul _).add hei, ?_⟩
  rw [integral_add (hxint.const_mul _) hei, integral_const_mul]
  have h := (le_abs_self (∫ t in Ioi (0 : ℝ), pairedDifference e x t)).trans heB
  have hquot : 4 * (2 * M) / blockLength m = 8 * M / blockLength m := by ring
  rw [hquot] at h
  exact add_le_add_right h _


private lemma ball_subset_coordinate_balls {n : ℕ} (x : Ambient n) (r : ℝ) :
    ball x r ⊆ Metric.ball x.1 r ×ˢ Metric.ball x.2 r := by
  intro y hy
  change 0 < r ∧ (y.1 - x.1) ^ 2 + ‖y.2 - x.2‖ ^ 2 < r ^ 2 at hy
  rw [mem_prod, Metric.mem_ball, Metric.mem_ball, Real.dist_eq, dist_eq_norm]
  constructor
  · have habs := abs_nonneg (y.1 - x.1)
    have hs : |y.1 - x.1| ^ 2 < r ^ 2 := by
      rw [sq_abs]
      linarith [hy.2, sq_nonneg ‖y.2 - x.2‖]
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg habs hy.1.le)]
  · have hn := norm_nonneg (y.2 - x.2)
    have hs : ‖y.2 - x.2‖ ^ 2 < r ^ 2 := by
      linarith [hy.2, sq_nonneg (y.1 - x.1)]
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hn hy.1.le)]

private lemma measure_le_mul_content {n : ℕ} (μ : Measure (Ambient n))
    (s : ℝ) (A : Set (Ambient n)) {K : ℝ≥0∞} (hK0 : K ≠ 0) (hK : K ≠ ∞)
    (h : ∀ (x : Ambient n) (r : ℝ≥0), μ (ball x r) ≤ K * (r : ℝ≥0∞) ^ s) :
    μ A ≤ K * content s A := by
  rw [content, ENNReal.mul_iInf_of_ne hK0 hK]
  refine le_iInf ?_
  intro c
  calc
    μ A ≤ μ (⋃ j, ball (c.val j).1 (c.val j).2) := measure_mono c.property
    _ ≤ ∑' j, μ (ball (c.val j).1 (c.val j).2) := measure_iUnion_le _
    _ ≤ ∑' j, K * ((c.val j).2 : ℝ≥0∞) ^ s := ENNReal.tsum_le_tsum fun j => h _ _
    _ = _ := ENNReal.tsum_mul_left

private noncomputable def unitBallMeasure (n : ℕ) : Measure (Transverse n) :=
  ((volume : Measure (Transverse n)) (Metric.ball 0 1))⁻¹ • volume.restrict (Metric.ball 0 1)

private lemma unitBallMeasure_self (n : ℕ) : unitBallMeasure n (Metric.ball 0 1) = 1 := by
  rw [unitBallMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_ball, inter_self]
  exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

private lemma unitBallMeasure_ball (n : ℕ) (x : Transverse n) (r : ℝ) (_ : 0 ≤ r) :
    unitBallMeasure n (Metric.ball x r) ≤ ENNReal.ofReal (1 * r ^ (n : ℝ)) := by
  by_cases hr : 0 < r
  · rw [unitBallMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_ball]
    refine le_trans (b := (volume (Metric.ball (0 : Transverse n) 1))⁻¹ * volume (Metric.ball x r)) ?_ ?_
    · gcongr
      exact inter_subset_left
    · rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace, Fintype.card_fin,
      mul_left_comm, ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne, mul_one, one_mul, Real.rpow_natCast, ENNReal.ofReal_pow hr.le]
  · rw [Metric.ball_eq_empty.mpr (le_of_not_gt hr), measure_empty]
    exact zero_le

private lemma grid_product_content {n : ℕ} {α : ℝ} (hα : 0 < α) (m : ℕ)
    {S : Set ℝ} {μ : Measure ℝ} (_hS : MeasurableSet S) (hmass : μ S = 1)
    (hμ : ∀ x r, 0 ≤ r → μ (Metric.ball x r) ≤ ENNReal.ofReal (500 * (r / blockLength m) ^ α))
    {A : Set (Ambient n)} (hA : S ×ˢ Metric.ball 0 1 ⊆ A) :
    1 ≤ ENNReal.ofReal (choquetMassConstant α m) * content (α + n) A := by
  let ν := unitBallMeasure n
  let : IsFiniteMeasure ν := ⟨by
    change unitBallMeasure n Set.univ < ⊤
    rw [unitBallMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne]
    exact ENNReal.one_lt_top⟩
  have hmass' : μ.prod ν (S ×ˢ Metric.ball 0 1) = 1 := by
    rw [Measure.prod_prod, hmass, unitBallMeasure_self, one_mul]
  rw [← hmass']
  refine (measure_mono hA).trans (measure_le_mul_content (μ.prod ν) _ A
    (ENNReal.ofReal_ne_zero_iff.mpr (choquetMassConstant_pos α m)) ENNReal.ofReal_ne_top ?_)
  intro x r
  refine (measure_mono (ball_subset_coordinate_balls x _)).trans ?_
  rw [ball_prod_same]
  have hμ' (y r' : ℝ) (hr' : 0 ≤ r') :
      μ (Metric.ball y r') ≤ ENNReal.ofReal (choquetMassConstant α m * r' ^ α) := by
    apply (hμ y r' hr').trans_eq
    rw [Real.div_rpow hr' (blockLength_pos m).le,
      div_eq_mul_inv, ← Real.rpow_neg (blockLength_pos m).le, choquetMassConstant]
    ring_nf
  simpa only [mul_one] using
    prod_ball_mass_bound μ ν (choquetMassConstant_pos α m).le (by norm_num : (0 : ℝ) ≤ 1)
      hα.le (Nat.cast_nonneg n) hμ' (unitBallMeasure_ball n) x r

private lemma input_cutoff_continuous {n : ℕ} :
    Continuous (transverseInputCutoff : Transverse n → ℝ) := by
  unfold transverseInputCutoff
  fun_prop

private lemma input_cutoff_support {n : ℕ} :
    Function.support (transverseInputCutoff : Transverse n → ℝ) ⊆ Metric.closedBall 0 3 := by
  intro z hz
  by_contra h
  have h' : 3 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using h
  apply hz
  unfold transverseInputCutoff
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private noncomputable def productInput {n : ℕ} (u : ℝ → ℝ) (x : Ambient n) : ℝ :=
  u x.1 * transverseInputCutoff x.2

private lemma productInput_inContentL1 {n : ℕ} {u : ℝ → ℝ}
    (hu : Continuous u) (hs : ∀ y, 1 < |y| → u y = 0) {s : ℝ} (hs' : 0 < s) :
    InContentL1 s (productInput (n := n) u) := by
  let v := productInput (n := n) u
  have hv : Continuous v :=
    (hu.comp continuous_fst).mul (input_cutoff_continuous.comp continuous_snd)
  have hsup : HasCompactSupport v := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod (isCompact_closedBall (0 : Transverse n) 3))
    intro x hx
    have hx₁ : |x.1| ≤ 1 := by
      by_contra! h
      exact hx (by simp [v, productInput, hs _ h])
    have hx₂ : x.2 ∈ Function.support (transverseInputCutoff : Transverse n → ℝ) := by
      intro h
      exact hx (by simp [v, productInput, h])
    exact ⟨abs_le.mp hx₁, input_cutoff_support hx₂⟩
  intro ε hε
  refine ⟨v, hv, hsup, ?_⟩
  have he : content (n := n) s ∅ = 0 := by
    unfold content
    apply le_antisymm ?_ bot_le
    let b : ℕ → Ambient n × ℝ≥0 := fun _ => (0, 0)
    simpa [b, ENNReal.zero_rpow_of_pos hs'] using
      (iInf_le (fun c : {b : ℕ → Ambient n × ℝ≥0 // ∅ ⊆ ⋃ j, ball (b j).1 (b j).2} =>
        ∑' j, ((c.val j).2 : ℝ≥0∞) ^ s) ⟨b, empty_subset _⟩)
  change choquet s (v - v) < _
  rw [sub_self, choquet]
  have hzero : (fun t : ℝ => content (n := n) s {x | t < |(0 : Ambient n → ℝ) x|}) =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have hs0 : {x : Ambient n | t < |(0 : Ambient n → ℝ) x|} = ∅ := by
      have ht' : 0 < t := ht
      ext x
      simp [ht'.le]
    exact hs0.symm ▸ he
  rw [lintegral_congr_ae hzero]
  change (∫⁻ _ : ℝ in Ioi 0, (0 : ℝ≥0∞)) < _
  rw [lintegral_zero]
  exact ENNReal.ofReal_pos.mpr hε


/-- For the transverse components, the contribution from a small annulus
vanishes by reflection in the transverse variables. -/
private lemma rest_component_productInput {n : ℕ} {u : ℝ → ℝ}
    (hu : Continuous u) (hus : ∀ y, 1 < |y| → u y = 0)
    {x : ℝ} {z : Transverse n} (hz : ‖z‖ ≤ 1) :
    ∃ R : Transverse n,
      Tendsto (rieszRestTruncation (productInput u) (x, z)) (𝓝[>] 0) (𝓝 R) := by
  let μ := (volume : Measure ℝ).prod (volume : Measure (Transverse n))
  let ρ := radiusSquared (n := n)
  let v := productInput (n := n) u
  let g (p : Ambient n) := (v ((x, z) - p) / ρ p ^ ((n + 2 : ℝ) / 2)) • p.2
  let tail (ε : ℝ) := {p : Ambient n | ε < ρ p}
  have hρ : Continuous ρ := by unfold ρ radiusSquared; fun_prop
  have hm (ε : ℝ) : MeasurableSet (tail ε) := measurableSet_lt measurable_const hρ.measurable
  have hv : Continuous v :=
    (hu.comp continuous_fst).mul (input_cutoff_continuous.comp continuous_snd)
  have hi (ε : ℝ) (hε : 0 < ε) : IntegrableOn g (tail ε) μ := by
    let G (p : Ambient n) := (v ((x, z) - p) / (max ε (ρ p)) ^ ((n + 2 : ℝ) / 2)) • p.2
    have hpow : Continuous (fun p => (max ε (ρ p)) ^ ((n + 2 : ℝ) / 2)) :=
      (continuous_const.max hρ).rpow_const fun _ => Or.inl (hε.trans_le (le_max_left _ _)).ne'
    have hG : Continuous G := by
      refine Continuous.smul (Continuous.div (hv.comp (continuous_const.sub continuous_id)) hpow ?_)
        continuous_snd
      exact fun p => (Real.rpow_pos_of_pos (hε.trans_le (le_max_left _ _)) _).ne'
    have hGc : HasCompactSupport G := by
      apply HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := x - 1) (b := x + 1)).prod (isCompact_closedBall z 3))
      intro p hp
      have hfirst : |x - p.1| ≤ 1 := by
        by_contra! h
        exact hp (by simp [G, v, productInput, hus _ h])
      have hrest : z - p.2 ∈ Function.support (transverseInputCutoff : Transverse n → ℝ) := by
        intro h
        exact hp (by simp [G, v, productInput, h])
      have hnorm : ‖z - p.2‖ ≤ 3 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using input_cutoff_support hrest
      refine ⟨⟨by linarith [(abs_le.mp hfirst).2], by linarith [(abs_le.mp hfirst).1]⟩, ?_⟩
      simpa [Metric.mem_closedBall, dist_comm p.2 z, dist_eq_norm] using hnorm
    refine (hG.integrable_of_hasCompactSupport hGc).integrableOn.congr_fun ?_ (hm ε)
    intro p hp
    have hp' : ε < ρ p := hp
    simp [G, g, max_eq_right hp'.le]
  refine ⟨rieszRestTruncation v (x, z) (1 / 2), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(nhdsGT_basis (0 : ℝ)).mem_iff.mpr
    ⟨1 / 2, by norm_num, subset_rfl⟩] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 / 2 := hε.2
  let annulus := tail ε \ tail (1 / 2)
  have hann : MeasurableSet annulus := (hm ε).diff (hm (1 / 2))
  have hann_subset : annulus ⊆ tail ε := sdiff_subset
  have htail_subset : tail (1 / 2) ⊆ tail ε := fun p hp => hε1.trans hp
  have hsplit : tail ε = tail (1 / 2) ∪ annulus := by
    ext p
    change p ∈ tail ε ↔ p ∈ tail (1 / 2) ∪ (tail ε \ tail (1 / 2))
    simp only [mem_union, Set.mem_sdiff]
    constructor
    · intro h
      by_cases hh : p ∈ tail (1 / 2)
      · exact Or.inl hh
      · exact Or.inr ⟨h, hh⟩
    · rintro (h | h)
      · exact htail_subset h
      · exact h.1
  have hzero : (∫ p in annulus, g p ∂μ) = 0 := by
    let reflection := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg (Transverse n))
    have hneg : MeasurePreserving (fun y : Transverse n => -y) volume volume :=
      ⟨continuous_neg.measurable, Measure.map_neg_eq_self _⟩
    have hreflection : MeasurePreserving reflection μ μ :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod hneg
    let f := annulus.indicator g
    have hf (p : Ambient n) : f (reflection p) = -f p := by
      have hval : reflection p = (p.1, -p.2) := rfl
      have hρsame : ρ (reflection p) = ρ p := by simp [hval, ρ, radiusSquared]
      have hmem : reflection p ∈ annulus ↔ p ∈ annulus := by
        change (ε < ρ (reflection p) ∧ ¬1 / 2 < ρ (reflection p)) ↔
          (ε < ρ p ∧ ¬1 / 2 < ρ p)
        rw [hρsame]
      by_cases hp : p ∈ annulus
      · have hr₀ : ρ p ≤ 1 / 2 := le_of_not_gt hp.2
        have hr : ‖p.2‖ < 1 := by
          change p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1 / 2 at hr₀
          by_contra! hs
          nlinarith [sq_nonneg p.1, mul_nonneg (sub_nonneg.mpr hs) (norm_nonneg p.2)]
        rw [show f (reflection p) = g (reflection p) from indicator_of_mem (hmem.mpr hp) _,
          show f p = g p from indicator_of_mem hp _]
        have hcut : transverseInputCutoff (z + p.2) = 1 := by
          simpa only [sub_neg_eq_add] using transverseInputCutoff_one hz
            (show ‖-p.2‖ < 1 by simpa using hr)
        have hρ' : ρ (p.1, -p.2) = ρ p := hval ▸ hρsame
        simp [g, v, productInput, hρ', hval, transverseInputCutoff_one hz hr, hcut, smul_neg]
      · rw [show f (reflection p) = 0 from indicator_of_notMem (hmem.not.mpr hp) _,
          show f p = 0 from indicator_of_notMem hp _, neg_zero]
    rw [← integral_indicator hann]
    change (∫ p, f p ∂μ) = 0
    have heq := hreflection.integral_comp' f
    simp_rw [hf, integral_neg] at heq
    have htwo : (2 : ℝ) • (∫ p, f p ∂μ) = 0 := by
      rw [two_smul]
      simpa only [neg_add_cancel] using
        (congrArg (fun q => q + ∫ p, f p ∂μ) heq).symm
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  change (∫ p in tail (1 / 2), g p ∂μ) = ∫ p in tail ε, g p ∂μ
  rw [hsplit, setIntegral_union disjoint_sdiff_right hann
    (hi _ (by norm_num)) ((hi ε hε0).mono_set hann_subset), hzero, add_zero]


private lemma first_component_productInput {n : ℕ} {u : ℝ → ℝ} (hu : Continuous u)
    {M x : ℝ} (hM : 0 ≤ M) (hub : ∀ y, ‖u y‖ ≤ M) (hus : ∀ y, 1 < |y| → u y = 0)
    (hx : |x| ≤ 1) (z : Transverse n) (hz : ‖z‖ ≤ 1)
    (hi : IntegrableOn (pairedDifference u x) (Ioi 0)) :
    let c := transverseConstant (volume : Measure (Transverse n))
    ‖(riesz (productInput u) (x, z)).1 -
        c * (∫ t in Ioi (0 : ℝ), pairedDifference u x t)‖ ≤
      (2 : ℝ) ^ ((n + 2 : ℝ) / 2) * (8 * M) * c := by
  let q (p : Transverse n) := transverseInputCutoff (z - p)
  have hq : Measurable q := input_cutoff_continuous.measurable.comp (measurable_const.sub measurable_id)
  have hux : Integrable (fun a : ℝ => u (x - a) * a) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    intro a ha
    by_contra! hn
    have h : 1 < |x - a| := by
      by_contra! h
      exact hn ⟨by linarith [(abs_le.mp hx).1, (abs_le.mp h).2],
        by linarith [(abs_le.mp hx).2, (abs_le.mp h).1]⟩
    exact ha (by simp [hus _ h])
  obtain ⟨ha, hbound⟩ := paired_weighted_integral_bound hu hx hM hub hus
  obtain ⟨R, hR, hRb⟩ := first_component_close_to_hilbert
    (volume : Measure (Transverse n)) x hu.measurable hux hq
    (transverseInputCutoff_shift_integrable _ z) (fun p => transverseInputCutoff_range (z - p))
    (fun _ hp => transverseInputCutoff_one hz hp) hi ha
  have hfin : Module.finrank ℝ (Transverse n) = n := by simp [Transverse]
  have heq : rieszFirstTruncation (productInput u) (x, z) =
      fun ε : ℝ => ∫ p in {p : ℝ × Transverse n | ε < p.1 ^ 2 + ‖p.2‖ ^ 2},
        u (x - p.1) * transverseKernel p.1 p.2 * q p.2
          ∂((volume : Measure ℝ).prod (volume : Measure (Transverse n))) := by
    funext ε
    apply setIntegral_congr_fun (by
      apply measurableSet_lt measurable_const
      unfold radiusSquared
      fun_prop)
    intro p _
    simp only [productInput, Prod.fst_sub, Prod.snd_sub, radiusSquared, q, transverseKernel, hfin]
    rw [show -(n + 2 : ℝ) / 2 = -((n + 2 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), div_eq_mul_inv]
    ring
  obtain ⟨R', hR'⟩ := rest_component_productInput hu hus hz
  have hv : Tendsto (fun ε => (rieszFirstTruncation (productInput u) (x, z) ε,
      rieszRestTruncation (productInput u) (x, z) ε)) (𝓝[>] 0) (𝓝 (R, R')) :=
    (heq.symm ▸ hR).prodMk_nhds hR'
  rw [riesz, hv.limUnder_eq]
  rw [hfin] at hRb
  refine hRb.trans ?_
  gcongr
  exact (transverseConstant_pos (volume : Measure (Transverse n))).le

private lemma abs_first_le_riesz_norm {n : ℕ} (y : Ambient n) :
    |y.1| ≤ Real.sqrt (radiusSquared y) := by
  unfold radiusSquared
  rw [← Real.sqrt_sq_eq_abs y.1]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem riesz_unbounded (n : ℕ) {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ u : Ambient n → ℝ, InContentL1 (α + n) u ∧
      (⨆ t : ℝ, ⨆ _ : 0 < t,
        ENNReal.ofReal t * content (α + n) {p | t < Real.sqrt (radiusSquared (riesz u p))}) = ⊤ := by
  let c := transverseConstant (volume : Measure (Transverse n))
  have hc : 0 < c := transverseConstant_pos _
  let M := Real.pi / 2
  have hM : 0 ≤ M := by positivity [Real.pi_pos]
  let D := (2 : ℝ) ^ ((n + 2 : ℝ) / 2) * (8 * M) * c
  let threshold (m : ℕ) : ℝ := (m + 1 : ℝ) * choquetMassConstant α m
  let error (m : ℕ) : ℝ := 8 * M / blockLength m
  let T (m : ℕ) : ℝ := (((threshold m + D) / c) + error m) / blockBase m
  have hex (m : ℕ) := block_with_large_hilbert hα hα' (blockBase m) (blockLength m)
    (blockLength_pos m) (T m)
  choose f S μ hf hb hs hsub hmeas hm hmass hhilbert using hex
  obtain ⟨u, hu, _, hub, hus, hwhole⟩ := combined_block_hilbert hM hf hb hs
  refine ⟨productInput u, productInput_inContentL1 hu hus (by positivity), ?_⟩
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun m => ?_
  have ht : 0 < threshold m := by
    unfold threshold
    positivity [choquetMassConstant_pos α m]
  let A : Set (Ambient n) := {p | threshold m < Real.sqrt (radiusSquared (riesz (productInput u) p))}
  have hA : S m ×ˢ Metric.ball 0 1 ⊆ A := by
    rintro ⟨x, z⟩ hp
    have hx := (hsub m) hp.1
    have hx' : x ∈ Icc (blockBase m) (blockBase m + blockLength m) := by
      exact ⟨by linarith [hx.1, blockLength_pos m], by linarith [hx.2, blockLength_pos m]⟩
    have hx'' : |x| ≤ 1 := by
      apply abs_le.mpr
      have hhalf := blockBase_le_half m
      have hpos := blockBase_pos m
      unfold blockLength at hx'
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have hz : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hp.2).le
    obtain ⟨hfi, hfl⟩ := hhilbert m x hp.1
    obtain ⟨hui, hul⟩ := hwhole m x hx' hfi
    have hB := blockBase_pos m
    have hmul := mul_lt_mul_of_pos_left hfl hB
    have hT : blockBase m * T m = (threshold m + D) / c + error m := by
      unfold T
      field_simp
    change (∫ t in Ioi (0 : ℝ), pairedDifference u x t) ≤
      blockBase m * (∫ t in Ioi (0 : ℝ), pairedDifference (f m) x t) + error m at hul
    have hHt : (∫ t in Ioi (0 : ℝ), pairedDifference u x t) < -((threshold m + D) / c) := by
      linarith
    have hHt' := mul_lt_mul_of_pos_left hHt hc
    rw [mul_neg, ← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne'] at hHt'
    have hR := first_component_productInput hu hM hub hus hx'' z hz hui
    change ‖(riesz (productInput u) (x, z)).1 -
      c * (∫ t in Ioi (0 : ℝ), pairedDifference u x t)‖ ≤ D at hR
    have hR' := (abs_le.mp hR).2
    have hneg : (riesz (productInput u) (x, z)).1 < -threshold m := by
      linarith
    exact (show threshold m < |(riesz (productInput u) (x, z)).1| by
      rw [abs_of_neg (by linarith)]
      linarith).trans_le (abs_first_le_riesz_norm _)
  have hcontent := grid_product_content hα m (hmeas m) (hm m) (hmass m) hA
  refine le_trans ?_ (le_iSup_of_le (threshold m) (le_iSup_of_le ht le_rfl))
  change (m : ℝ≥0∞) ≤ ENNReal.ofReal (threshold m) * content (α + n) A
  calc
    (m : ℝ≥0∞) ≤ ENNReal.ofReal (m + 1 : ℝ) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      exact le_add_right le_rfl
    _ ≤ ENNReal.ofReal (m + 1 : ℝ) *
        (ENNReal.ofReal (choquetMassConstant α m) * content (α + n) A) := by
      nth_rw 1 [← mul_one (ENNReal.ofReal (m + 1 : ℝ))]
      gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end SpectorRiesz

open OMA.S_arxiv_1906_05541

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_05541.main := by
  intro n _ β hβ hβ'
  have hs : 1 - β + (n : ℝ) = (n : ℝ) + 1 - β := by ring
  rw [← hs]
  exact SpectorRiesz.riesz_unbounded n (sub_pos.mpr hβ') (by linarith)
