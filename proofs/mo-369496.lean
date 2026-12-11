import OMAStatements.S_mo_369496

namespace OMA.S_mo_369496

open Set Filter Topology Complex InnerProductSpace Laplacian
open scoped Manifold ContDiff Interval

private theorem boundary_iff (z : ClosedHalfPlane) :
    halfPlaneModel.IsBoundaryPoint z ↔ height z = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_eq ℝ,
    frontier_eq_closure_inter_closure]
  have hr : range (halfPlaneModel : ClosedHalfPlane → ℂ) = {w | 0 ≤ w.im} := by
    ext w
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.property, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
  have hc : ({w : ℂ | 0 ≤ w.im} : Set ℂ)ᶜ = {w | w.im < 0} := by
    ext w
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  rw [hr, hc, Complex.closure_setOfPred_im_lt,
    (isClosed_le continuous_const Complex.continuous_im).closure_eq]
  change (0 ≤ z.val.im ∧ z.val.im ≤ 0) ↔ z.val.im = 0
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => by simp [h]⟩

private theorem connected_boundary :
    IsConnected {z : ClosedHalfPlane | halfPlaneModel.IsBoundaryPoint z} := by
  let realPoint : ℝ → ClosedHalfPlane := fun x => ⟨(x : ℂ), by simp⟩
  have hct : Continuous realPoint := Complex.continuous_ofReal.subtype_mk _
  have hr : range realPoint = {z : ClosedHalfPlane | halfPlaneModel.IsBoundaryPoint z} := by
    ext z
    rw [mem_ofPred_eq, boundary_iff]
    constructor
    · rintro ⟨x, rfl⟩
      simp [height, realPoint]
    · intro h
      refine ⟨z.val.re, Subtype.ext (Complex.ext (by simp [realPoint]) ?_)⟩
      simpa [realPoint, height] using h.symm
  rw [← hr]
  exact isConnected_range hct

private theorem height_harmonic : HarmonicOnNhd Complex.im interiorHalfPlane := by
  intro z _
  refine ⟨Complex.imCLM.contDiff.contDiffAt, Filter.Eventually.of_forall fun w => ?_⟩
  change (Δ (Complex.imCLM : ℂ → ℝ)) w = 0
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have hconst : iteratedFDeriv ℝ 1 (Complex.imCLM : ℂ → ℝ) =
      fun _ => iteratedFDeriv ℝ 1 (Complex.imCLM : ℂ → ℝ) 0 := by
    ext v m
    simp [iteratedFDeriv_one_apply]
  simp only [iteratedFDeriv_succ_apply_left]
  have hzero : fderiv ℝ (iteratedFDeriv ℝ 1 (Complex.imCLM : ℂ → ℝ)) w = 0 := by
    rw [hconst]
    exact congrFun (fderiv_const _) w
  simp [hzero]

private noncomputable def realCollapse (y x : ℝ) : ℝ :=
  x + (Real.sqrt ((x - 1)^2 + y^2) - Real.sqrt ((x + 1)^2 + y^2)) / 2

private theorem continuous_collapse : Continuous collapse := by
  change Continuous (fun z : ℂ => (Complex.equivRealProdCLM.symm
    (realCollapse z.im z.re, z.im)))
  apply Complex.equivRealProdCLM.symm.continuous.comp
  unfold realCollapse
  fun_prop

private theorem smooth_collapse : ContDiffOn ℝ ∞ collapse interiorHalfPlane := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hs : ContDiffOn ℝ ∞
      (fun z : ℂ => Real.sqrt ((z.re - 1)^2 + z.im^2)) interiorHalfPlane := by
    apply ContDiffOn.sqrt (ContDiff.contDiffOn (by fun_prop))
    intro z hz
    have hz' : 0 < z.im := hz
    positivity
  have ht : ContDiffOn ℝ ∞
      (fun z : ℂ => Real.sqrt ((z.re + 1)^2 + z.im^2)) interiorHalfPlane := by
    apply ContDiffOn.sqrt (ContDiff.contDiffOn (by fun_prop))
    intro z hz
    have hz' : 0 < z.im := hz
    positivity
  change ContDiffOn ℝ ∞
    (fun z : ℂ => Complex.equivRealProdCLM.symm
      (z.re + (Real.sqrt ((z.re - 1)^2 + z.im^2) -
        Real.sqrt ((z.re + 1)^2 + z.im^2)) / 2, z.im)) interiorHalfPlane
  apply Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
  fun_prop

private theorem realCollapse_deriv {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (realCollapse y)
      (1 + ((x - 1) / Real.sqrt ((x - 1)^2 + y^2) -
        (x + 1) / Real.sqrt ((x + 1)^2 + y^2)) / 2) x := by
  have h₁' : HasDerivAt (fun t : ℝ => (t - 1)^2 + y^2) (2 * (x - 1)) x := by
    simpa [id, mul_assoc] using (((hasDerivAt_id x).sub_const 1).pow 2).add_const (y^2)
  have h₂' : HasDerivAt (fun t : ℝ => (t + 1)^2 + y^2) (2 * (x + 1)) x := by
    simpa [id, mul_assoc] using (((hasDerivAt_id x).add_const 1).pow 2).add_const (y^2)
  have hs : 0 < (x - 1)^2 + y^2 := by positivity
  have ht : 0 < (x + 1)^2 + y^2 := by positivity
  have h₁ := h₁'.sqrt hs.ne'
  have h₂ := h₂'.sqrt ht.ne'
  have cancelTwo (a b : ℝ) (hb : b ≠ 0) : 2 * a / (2 * b) = a / b := by
    field_simp
  rw [cancelTwo _ _ (Real.sqrt_pos.2 hs).ne'] at h₁
  rw [cancelTwo _ _ (Real.sqrt_pos.2 ht).ne'] at h₂
  exact (hasDerivAt_id x).add ((h₁.sub h₂).div_const 2)

private theorem realCollapse_deriv_pos {y : ℝ} (hy : 0 < y) (x : ℝ) :
    0 < deriv (realCollapse y) x := by
  rw [(realCollapse_deriv hy x).deriv]
  have hr (t : ℝ) : |t| < Real.sqrt (t^2 + y^2) := by
    rw [← Real.sqrt_sq_eq_abs t]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hy))
  have h₁ := hr (x - 1)
  have h₂ := hr (x + 1)
  have hs : 0 < Real.sqrt ((x - 1)^2 + y^2) := lt_of_le_of_lt (abs_nonneg _) h₁
  have ht : 0 < Real.sqrt ((x + 1)^2 + y^2) := lt_of_le_of_lt (abs_nonneg _) h₂
  have hleft : -1 < (x - 1) / Real.sqrt ((x - 1)^2 + y^2) := by
    rw [lt_div_iff₀ hs]
    linarith [(abs_lt.mp h₁).1]
  have hright : (x + 1) / Real.sqrt ((x + 1)^2 + y^2) < 1 := by
    rw [div_lt_iff₀ ht]
    linarith [(abs_lt.mp h₂).2]
  linarith

private theorem realCollapse_bounded (y x : ℝ) : |realCollapse y x - x| ≤ 1 := by
  have hb := abs_dist_sub_le (1 : ℂ) (-1 : ℂ) (⟨x, y⟩ : ℂ)
  rw [dist_comm (1 : ℂ) (⟨x, y⟩ : ℂ), dist_comm (-1 : ℂ) (⟨x, y⟩ : ℂ)] at hb
  rw [Complex.dist_eq_re_im (⟨x, y⟩ : ℂ), Complex.dist_eq_re_im (⟨x, y⟩ : ℂ),
    Complex.dist_eq_re_im (1 : ℂ) (-1 : ℂ)] at hb
  simp only [one_re, one_im, neg_re, neg_im, neg_zero, sub_zero] at hb
  have htwo : Real.sqrt ((1 - -1 : ℝ)^2 + 0^2) = 2 := by
    rw [show ((1 - -1 : ℝ)^2 + 0^2) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [htwo] at hb
  rw [realCollapse, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  simpa using hb

private theorem realCollapse_surj (y t : ℝ) : ∃ x, realCollapse y x = t := by
  have hc : Continuous (realCollapse y) := by unfold realCollapse; fun_prop
  have h₁ := abs_le.mp (realCollapse_bounded y (t - 2))
  have h₂ := abs_le.mp (realCollapse_bounded y (t + 2))
  have ht : t ∈ Icc (realCollapse y (t - 2)) (realCollapse y (t + 2)) :=
    ⟨by linarith [h₁.2], by linarith [h₂.1]⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : t - 2 ≤ t + 2) hc.continuousOn ht
  exact ⟨x, hx⟩

private theorem collapse_surj {s : Set ℝ} :
    SurjOn collapse (Complex.im ⁻¹' s) (Complex.im ⁻¹' s) := by
  intro z hz
  obtain ⟨x, hx⟩ := realCollapse_surj z.im z.re
  exact ⟨⟨x, z.im⟩, hz, Complex.ext hx rfl⟩

private theorem collapse_inj : InjOn collapse interiorHalfPlane := by
  intro z hz w _ he
  have hi : z.im = w.im := by
    have hh := congrArg Complex.im he
    exact hh
  have hr : realCollapse z.im z.re = realCollapse z.im w.re := by
    have hh := congrArg Complex.re he
    change realCollapse z.im z.re = realCollapse w.im w.re at hh
    simpa only [hi] using hh
  exact Complex.ext ((strictMono_of_deriv_pos (realCollapse_deriv_pos hz)).injective hr) hi

private theorem collapse_fderiv_inj (z : ℂ) (hz : z ∈ interiorHalfPlane) :
    Function.Injective (fderiv ℝ collapse z) := by
  have hopen : IsOpen interiorHalfPlane := isOpen_lt continuous_const Complex.continuous_im
  have hd := (smooth_collapse.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hi : Complex.imCLM.comp (fderiv ℝ collapse z) = Complex.imCLM := by
    have hd₁ := Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt
    exact hd₁.unique Complex.imCLM.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * Complex.I) 1 z.re := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := z.re)).hasDerivAt.add_const
      ((z.im : ℂ) * Complex.I)
  have hzline : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have hd₁ : HasFDerivAt collapse (fderiv ℝ collapse z)
      ((fun t : ℝ => (t : ℂ) + (z.im : ℂ) * Complex.I) z.re) := by
    simpa only [hzline] using hd.hasFDerivAt
  have hcomp := hd₁.comp_hasDerivAt z.re hline
  have hchain := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.re hcomp
  have heq : Complex.re (fderiv ℝ collapse z 1) = deriv (realCollapse z.im) z.re := by
    have heqf : (fun t : ℝ => Complex.re (collapse ((t : ℂ) + (z.im : ℂ) * Complex.I))) =
        realCollapse z.im := by
      ext t
      simp [collapse, realCollapse, Complex.mul_re, Complex.mul_im]
    have hh := hchain.deriv.symm
    change Complex.re (fderiv ℝ collapse z 1) =
      deriv (fun t : ℝ => Complex.re (collapse ((t : ℂ) + (z.im : ℂ) * Complex.I))) z.re at hh
    rwa [heqf] at hh
  intro u v huv
  have hzero : (fderiv ℝ collapse z) (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have him : (u - v).im = 0 := by
    have hh := DFunLike.congr_fun hi (u - v)
    simpa [hzero] using hh.symm
  have hv : u - v = (u - v).re • (1 : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hv, map_smul] at hzero
  have hp := realCollapse_deriv_pos hz z.re
  have hr := congrArg Complex.re hzero
  rw [Complex.smul_re, heq] at hr
  have hre : (u - v).re = 0 := (mul_eq_zero.mp hr).resolve_right hp.ne'
  exact sub_eq_zero.mp (Complex.ext hre him)

end OMA.S_mo_369496

namespace OMA.S_mo_369496

open Set Filter Topology Complex MeasureTheory
open scoped Interval

private theorem vertical_integral_max (f : ℝ → ℂ) (hf : Continuous f)
    (hz : ∀ t ≤ 0, f t = 0) (a b : ℝ) :
    (∫ t in a..b, f t) = ∫ t in (max a 0)..(max b 0), f t := by
  have hzero (t : ℝ) : (∫ x in t..(max t 0), f x) = 0 := by
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht]
      apply intervalIntegral.integral_zero_ae
      filter_upwards with x hx
      apply hz
      rw [uIoc_of_le ht] at hx
      exact hx.2
    · rw [max_eq_left ht.le, intervalIntegral.integral_same]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a (max a 0)) (hf.intervalIntegrable (μ := volume) (max a 0) (max b 0))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a b) (hf.intervalIntegrable (μ := volume) b (max b 0))
  rw [hzero a, zero_add] at h₁
  rw [hzero b, add_zero] at h₂
  exact h₂.trans h₁.symm

private theorem holomorphic_zero_from_strip (g : ℂ → ℂ) (hg : Continuous g)
    (hd : DifferentiableOn ℂ g interiorHalfPlane) {a b : ℝ} (hab : a < b)
    (hz : ∀ z : ℂ, z.re ∈ Ioo a b → z.im ≤ 0 → g z = 0) :
    EqOn g (fun _ => 0) interiorHalfPlane := by
  let strip : Set ℂ := {z | z.re ∈ Ioo a b}
  have hStrip : IsOpen strip := (isOpen_Ioo.preimage Complex.continuous_re)
  have hH : IsOpen interiorHalfPlane := isOpen_lt continuous_const Complex.continuous_im
  have hConservative : IsConservativeOn g strip := by
    intro z w hrect
    have hzre : z.re ∈ Ioo a b := hrect (by
      change z ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]
      exact mem_reProdIm.mpr ⟨left_mem_uIcc, left_mem_uIcc⟩)
    have hwre : w.re ∈ Ioo a b := hrect (by
      change w ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]
      exact mem_reProdIm.mpr ⟨right_mem_uIcc, right_mem_uIcc⟩)
    suffices h' :
        (∫ x : ℝ in z.re..w.re, g ((x : ℂ) + (z.im : ℂ) * I)) -
        (∫ x : ℝ in z.re..w.re, g ((x : ℂ) + (w.im : ℂ) * I)) +
        I • (∫ y : ℝ in z.im..w.im, g ((w.re : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in z.im..w.im, g ((z.re : ℂ) + (y : ℂ) * I)) = 0 by
      rwa [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
    have hhoriz (t : ℝ) :
        (∫ x : ℝ in z.re..w.re, g ((x : ℂ) + (t : ℂ) * I)) =
        ∫ x : ℝ in z.re..w.re, g ((x : ℂ) + (max t 0 : ℝ) * I) := by
      by_cases ht : 0 ≤ t
      · simp [max_eq_left ht]
      · apply intervalIntegral.integral_congr
        intro x hx
        have hxa : a < x := (lt_min hzre.1 hwre.1).trans_le hx.1
        have hxb : x < b := hx.2.trans_lt (max_lt hzre.2 hwre.2)
        change g ((x : ℂ) + (t : ℂ) * I) = g ((x : ℂ) + (max t 0 : ℝ) * I)
        rw [max_eq_right (le_of_not_ge ht)]
        have hz₁ := hz ((x : ℂ) + (t : ℂ) * I)
          (by simpa using And.intro hxa hxb) (by simpa using le_of_not_ge ht)
        have hz₂ := hz ((x : ℂ) + (0 : ℝ) * I)
          (by simpa using And.intro hxa hxb) (by simp)
        exact hz₁.trans hz₂.symm
    have hvert (r : ℝ) (hr : r ∈ Ioo a b) :
        (∫ y : ℝ in z.im..w.im, g ((r : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in (max z.im 0)..(max w.im 0), g ((r : ℂ) + (y : ℂ) * I) :=
      vertical_integral_max _ (by fun_prop)
        (fun _ ht => hz _ (by simpa using hr) (by simpa using ht)) _ _
    rw [hhoriz z.im, hhoriz w.im, hvert w.re hwre, hvert z.re hzre]
    let z' : ℂ := ⟨z.re, max z.im 0⟩
    let w' : ℂ := ⟨w.re, max w.im 0⟩
    exact integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g z' w'
      hg.continuousOn (hd.mono fun p hp => by
        exact (le_min (le_max_right z.im 0) (le_max_right w.im 0)).trans_lt hp.2.1)
  have hDiff : DifferentiableOn ℂ g strip :=
    (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hStrip).mp
      ⟨hConservative, hg.continuousOn⟩
  let middle := (a + b) / 2
  have hm : middle ∈ Ioo a b := ⟨by dsimp [middle]; linarith, by dsimp [middle]; linarith⟩
  let below : ℂ := ⟨middle, -1⟩
  let above : ℂ := ⟨middle, 1⟩
  have hbelow : below ∈ strip := hm
  have habove : above ∈ strip := hm
  have haboveH : above ∈ interiorHalfPlane := by change (0 : ℝ) < 1; norm_num
  have hLow : {z : ℂ | z.im < 0} ∈ 𝓝 below :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by change (-1 : ℝ) < 0; norm_num)
  have hZeroStrip : EqOn g (fun _ => 0) strip :=
    (hDiff.analyticOnNhd hStrip).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).isPreconnected)
      hbelow (by
        filter_upwards [hStrip.mem_nhds hbelow, hLow] with p hp hpl
        exact hz p hp (le_of_lt hpl))
  exact (hd.analyticOnNhd hH).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected haboveH
    (by filter_upwards [hStrip.mem_nhds habove] with p hp using hZeroStrip hp)

private theorem collapse_zero_on_segment {z : ℂ} (hi : z.im = 0)
    (hx : z.re ∈ Icc (-1 : ℝ) 1) : collapse z = 0 := by
  apply Complex.ext
  · change z.re + (Real.sqrt ((z.re - 1)^2 + z.im^2) -
      Real.sqrt ((z.re + 1)^2 + z.im^2)) / 2 = 0
    simp only [hi, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonneg (by linarith [hx.1])]
    ring
  · exact hi

private theorem no_extension :
    ¬ (∃ e : ClosedHalfPlane ≃ₜ ClosedHalfPlane,
      (∀ z : ClosedHalfPlane, 0 < height z ↔ 0 < height (e z)) ∧
      DifferentiableOn ℂ (inverseInCoordinates e) interiorHalfPlane) := by
  rintro ⟨e, he, hd⟩
  let realPoint : ℝ → ClosedHalfPlane := fun x => ⟨(x : ℂ), by simp⟩
  let imageRe : ℝ → ℝ := fun x => (e (realPoint x)).val.re
  have hcReal : Continuous realPoint := Complex.continuous_ofReal.subtype_mk _
  have hcImage : Continuous imageRe := Complex.continuous_re.comp
    (continuous_subtype_val.comp (e.continuous.comp hcReal))
  have hiImage (x : ℝ) : (e (realPoint x)).val.im = 0 := by
    refine le_antisymm (le_of_not_gt fun hx => ?_) (e (realPoint x)).property
    have := (he (realPoint x)).mpr hx
    simp [height, realPoint] at this
  have hImageInj : Function.Injective imageRe := by
    intro x y hxy
    have hr : realPoint x = realPoint y := e.injective
      (Subtype.ext (Complex.ext hxy ((hiImage x).trans (hiImage y).symm)))
    exact congrArg (fun z : ClosedHalfPlane => z.val.re) hr
  let a := min (imageRe (-1)) (imageRe 1)
  let b := max (imageRe (-1)) (imageRe 1)
  have hab : a < b := min_lt_max.mpr (fun h => by linarith [hImageInj h])
  have hIcc : Set.Icc a b ⊆ imageRe '' Icc (-1 : ℝ) 1 := by
    have hOrd := ((isPreconnected_Icc (a := (-1 : ℝ)) (b := 1)).image imageRe hcImage.continuousOn).ordConnected
    have hl : imageRe (-1) ∈ imageRe '' Icc (-1 : ℝ) 1 :=
      mem_image_of_mem _ (by norm_num)
    have hr : imageRe 1 ∈ imageRe '' Icc (-1 : ℝ) 1 :=
      mem_image_of_mem _ (by norm_num)
    change Icc (min _ _) (max _ _) ⊆ _
    rcases le_total (imageRe (-1)) (imageRe 1) with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact hOrd.out hl hr
    · rw [min_eq_right h, max_eq_left h]
      exact hOrd.out hr hl
  let g : ℂ → ℂ := fun z => collapse (e.symm (halfPlaneModel.toPartialEquiv.symm z)).val
  have hg : Continuous g := continuous_collapse.comp
    (continuous_subtype_val.comp (e.continuous_symm.comp halfPlaneModel.continuous_invFun))
  have hClamp (z : ℂ) (hz : 0 ≤ z.im) :
      halfPlaneModel.toPartialEquiv.symm z = (⟨z, hz⟩ : ClosedHalfPlane) :=
    Subtype.ext (Complex.ext rfl (max_eq_left hz))
  have hgEq : EqOn g (inverseInCoordinates e) interiorHalfPlane := by
    intro z hz
    have hp : 0 ≤ z.im := le_of_lt hz
    change collapse (e.symm (halfPlaneModel.toPartialEquiv.symm z)).val = inverseInCoordinates e z
    rw [hClamp z hp, inverseInCoordinates, dif_pos hp]
  have hdg : DifferentiableOn ℂ g interiorHalfPlane :=
    hd.congr (fun z hz => hgEq hz)
  have hgzero (z : ℂ) (hx : z.re ∈ Ioo a b) (hz : z.im ≤ 0) : g z = 0 := by
    obtain ⟨x, hxI, hxRe⟩ := hIcc ⟨hx.1.le, hx.2.le⟩
    have hpt : halfPlaneModel.toPartialEquiv.symm z = e (realPoint x) := by
      apply Subtype.ext
      exact Complex.ext hxRe.symm ((max_eq_right hz).trans (hiImage x).symm)
    have hxx : (realPoint x).val.re ∈ Icc (-1 : ℝ) 1 := hxI
    rw [show g z = collapse (e.symm (halfPlaneModel.toPartialEquiv.symm z)).val from rfl,
      hpt, e.symm_apply_apply]
    exact collapse_zero_on_segment (by simp [realPoint]) hxx
  have hzero := holomorphic_zero_from_strip g hg hdg hab hgzero
  have hi : Complex.I ∈ interiorHalfPlane := by simp [interiorHalfPlane]
  have heI : 0 < height (e.symm ⟨Complex.I, by simp⟩) := by
    apply (he _).mpr
    simp [height]
  have hh := congrArg Complex.im (hzero hi)
  rw [show g Complex.I = collapse (e.symm (halfPlaneModel.toPartialEquiv.symm Complex.I)).val from rfl,
    hClamp Complex.I (by simp)] at hh
  exact heI.ne' hh

end OMA.S_mo_369496

open Set InnerProductSpace
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_369496.main := by
  open OMA.S_mo_369496 in
  have hc : SimplyConnectedSpace ClosedHalfPlane := by
    let _ : ContractibleSpace ClosedHalfPlane :=
      (convex_halfSpace_im_ge 0).contractibleSpace ⟨0, by simp⟩
    infer_instance
  open OMA.S_mo_369496 in
  refine ⟨hc, inferInstance, ?_, height_harmonic, ?_, connected_boundary, ?_,
    continuous_collapse, collapse_surj (s := Ici 0), ?_, smooth_collapse,
    collapse_fderiv_inj, fun _ => rfl, no_extension⟩
  · exact Complex.imCLM.contMDiff.comp halfPlaneModel.contMDiff
  · exact ⟨⟨0, by simp⟩, (boundary_iff _).mpr rfl⟩
  · intro z
    rw [boundary_iff]
    exact ⟨id, fun h => lt_of_le_of_ne z.property (Ne.symm h)⟩
  · exact ⟨fun _ hz => hz, collapse_inj, collapse_surj (s := Ioi 0)⟩
