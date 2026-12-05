import OMAStatements.S_mo_275198

open Set Metric Filter Function
open scoped Topology ContDiff
open OMA.S_mo_275198

namespace OMA.Mo275198

noncomputable section

private def radiusSq (z : ℂ) : ℝ := Complex.normSq z

private lemma radiusSq_eq (z : ℂ) : radiusSq z = ‖z‖ ^ 2 := by
  simpa [radiusSq] using (Complex.sq_norm z).symm

private lemma smooth_radiusSq : ContDiff ℝ ∞ radiusSq := by
  change ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im)
  have hr : ContDiff ℝ ∞ (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ (Complex.im : ℂ → ℝ) := Complex.imCLM.contDiff
  exact (hr.mul hr).add (hi.mul hi)

private def cutoff (z : ℂ) : ℝ := Real.smoothTransition (1 - radiusSq z)

private lemma smooth_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub smooth_radiusSq)

private def rotate (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((t * cutoff z) : ℝ)) * z

private lemma norm_rotate (t : ℝ) (z : ℂ) : ‖rotate t z‖ = ‖z‖ := by
  change ‖Complex.exp (Complex.I * ↑(t * cutoff z)) * z‖ = ‖z‖
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

private lemma rotate_add (t s : ℝ) (z : ℂ) :
    rotate t (rotate s z) = rotate (t + s) z := by
  have hc : cutoff (rotate s z) = cutoff z := by
    simp [cutoff, radiusSq_eq, norm_rotate]
  change Complex.exp (Complex.I * ↑(t * cutoff (rotate s z))) * rotate s z = _
  rw [hc]
  unfold rotate
  rw [add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private def rotEquiv (t : ℝ) : PlaneMap where
  toFun := rotate t
  invFun := rotate (-t)
  left_inv z := by rw [rotate_add, neg_add_cancel]; simp [rotate]
  right_inv z := by rw [rotate_add, add_neg_cancel]; simp [rotate]

private lemma smooth_rotate : ContDiff ℝ ∞ (fun p : ℝ × ℂ => rotate p.1 p.2) := by
  apply ContDiff.mul _ contDiff_snd
  apply (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).comp
  apply contDiff_const.mul
  exact Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (smooth_cutoff.comp contDiff_snd))

private lemma rotate_eq_self (t : ℝ) (z : ℂ) (hz : 1 ≤ ‖z‖) : rotate t z = z := by
  have h : cutoff z = 0 := Real.smoothTransition.zero_of_nonpos (by
    rw [radiusSq_eq]
    nlinarith [sq_nonneg (‖z‖ - 1)])
  simp [rotate, h]

private lemma rotEquiv_isotopic : IsCompactlyIsotopic (rotEquiv 1) := by
  refine ⟨rotEquiv, 1, ?_, rfl, smooth_rotate.contDiffOn, ?_⟩
  · ext z
    simp [rotEquiv, rotate]
  · intro t ht
    refine ⟨smooth_rotate.comp (contDiff_const.prodMk contDiff_id), ?_⟩
    exact fun z hz => rotate_eq_self t z hz


private def scale (t r : ℝ) : ℝ := 1 - t / 2 * Real.smoothTransition (1 - r)

private lemma smooth_scale : ContDiff ℝ ∞ (fun p : ℝ × ℝ => scale p.1 p.2) := by
  apply contDiff_const.sub
  exact (contDiff_fst.div_const _).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub contDiff_snd))

private lemma scale_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    1 / 2 ≤ scale t r ∧ scale t r ≤ 1 := by
  obtain ⟨ht₀, ht₁⟩ := ht
  unfold scale
  constructor <;> nlinarith [Real.smoothTransition.nonneg (1 - r),
    Real.smoothTransition.le_one (1 - r),
    mul_nonneg ht₀ (Real.smoothTransition.nonneg (1 - r)),
    mul_nonneg ht₀ (sub_nonneg.mpr (Real.smoothTransition.le_one (1 - r)))]

private lemma scale_mono {t : ℝ} (ht : 0 ≤ t) : Monotone (scale t) := by
  intro a b hab
  have hs := Real.smoothTransition.monotone (show 1 - b ≤ 1 - a by linarith)
  unfold scale
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ t / 2 by positivity)]

private lemma scale_eq_one {t r : ℝ} (hr : 1 ≤ r) : scale t r = 1 := by
  simp [scale, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr)]

private def changeRadius (t r : ℝ) : ℝ := r * scale t r ^ 2

private lemma smooth_changeRadius (t : ℝ) : ContDiff ℝ ∞ (changeRadius t) :=
  contDiff_id.mul ((smooth_scale.comp (contDiff_const.prodMk contDiff_id)).pow 2)

private lemma deriv_changeRadius_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    0 < deriv (changeRadius t) r := by
  have hs : DifferentiableAt ℝ (scale t) r :=
    (smooth_scale.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.differentiableAt (by simp)
  have hp : 0 < scale t r := lt_of_lt_of_le (by norm_num) (scale_bounds ht r).1
  have hd : HasDerivAt (changeRadius t)
      (1 * scale t r ^ 2 + r * (2 * scale t r ^ (2 - 1) * deriv (scale t) r)) r :=
    (hasDerivAt_id r).mul (hs.hasDerivAt.pow 2)
  rw [hd.deriv]
  have ha : 0 ≤ deriv (scale t) r := (scale_mono ht.1).deriv_nonneg
  by_cases hr : 0 ≤ r
  · exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg hr (mul_nonneg (by positivity) ha))
  · have hc : deriv (scale t) r = 0 := by
      have he : scale t =ᶠ[𝓝 r] fun _ => 1 - t / 2 := by
        filter_upwards [gt_mem_nhds (show r < 0 by linarith)] with u hu
        simp [scale, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - u)]
      rw [he.deriv_eq]
      simp
    rw [hc]
    simpa using (pow_pos hp 2)

private lemma changeRadius_surj {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Surjective (changeRadius t) := by
  intro y
  let a := -4 * |y| - 4
  let b := |y| + 1
  have ha : a < 0 := by dsimp [a]; linarith [abs_nonneg y]
  have hb : 1 ≤ b := by dsimp [b]; linarith [abs_nonneg y]
  have ha' : changeRadius t a ≤ y := by
    have hs := (scale_bounds ht a).1
    have hh : (1 : ℝ) / 4 ≤ scale t a ^ 2 := by nlinarith
    calc
      changeRadius t a ≤ a * (1 / 4) := mul_le_mul_of_nonpos_left hh ha.le
      _ ≤ y := by dsimp [a]; linarith [neg_abs_le y]
  have hb' : y ≤ changeRadius t b := by
    simp only [changeRadius, scale_eq_one hb, one_pow, mul_one]
    dsimp [b]
    linarith [le_abs_self y]
  exact intermediate_value_Icc (by linarith : a ≤ b)
    (smooth_changeRadius t).continuous.continuousOn ⟨ha', hb'⟩ |>.imp fun _ hx => hx.2

private def radiusEquiv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (changeRadius t)
    (strictMono_of_deriv_pos (deriv_changeRadius_pos ht)) (changeRadius_surj ht)).toHomeomorph

private lemma smooth_radiusInv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (radiusEquiv ht).symm :=
  (radiusEquiv ht).contDiff_symm_deriv (fun r => (deriv_changeRadius_pos ht r).ne')
    (fun r => ((smooth_changeRadius t).differentiable (by simp) r).hasDerivAt)
    (smooth_changeRadius t)

private def squeeze (t : ℝ) (z : ℂ) : ℂ := scale t (radiusSq z) • z

private lemma radiusSq_squeeze (t : ℝ) (z : ℂ) :
    radiusSq (squeeze t z) = changeRadius t (radiusSq z) := by
  simp only [squeeze, radiusSq_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, changeRadius]
  ring

private def squeezeEquiv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : PlaneMap where
  toFun := squeeze t
  invFun z := (scale t ((radiusEquiv ht).symm (radiusSq z)))⁻¹ • z
  left_inv z := by
    have h : (radiusEquiv ht).symm (radiusSq (squeeze t z)) = radiusSq z := by
      rw [radiusSq_squeeze]
      exact (radiusEquiv ht).symm_apply_apply _
    change (scale t ((radiusEquiv ht).symm (radiusSq (squeeze t z))))⁻¹ • squeeze t z = z
    rw [h]
    exact inv_smul_smul₀ (by linarith [(scale_bounds ht (radiusSq z)).1]) _
  right_inv z := by
    let r := (radiusEquiv ht).symm (radiusSq z)
    have hr : r * scale t r ^ 2 = radiusSq z := (radiusEquiv ht).apply_symm_apply _
    have hs : scale t r ≠ 0 := by linarith [(scale_bounds ht r).1]
    have h : radiusSq ((scale t r)⁻¹ • z) = r := by
      simp only [radiusSq_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at *
      rw [inv_pow, ← hr]
      field_simp
    change scale t (radiusSq ((scale t r)⁻¹ • z)) • ((scale t r)⁻¹ • z) = z
    rw [h]
    exact smul_inv_smul₀ hs _

private lemma smooth_squeeze : ContDiff ℝ ∞ (fun p : ℝ × ℂ => squeeze p.1 p.2) :=
  (smooth_scale.comp (contDiff_fst.prodMk (smooth_radiusSq.comp contDiff_snd))).smul contDiff_snd

private lemma smooth_squeeze_inv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (squeezeEquiv ht).symm := by
  apply ContDiff.smul _ contDiff_id
  apply ContDiff.inv
  · exact smooth_scale.comp
      (contDiff_const.prodMk ((smooth_radiusInv ht).comp smooth_radiusSq))
  · intro z
    linarith [(scale_bounds ht ((radiusEquiv ht).symm (radiusSq z))).1]

private lemma squeezeEquiv_isotopic :
    IsCompactlyIsotopic (squeezeEquiv (by norm_num : (1 : ℝ) ∈ Icc 0 1)) := by
  classical
  let H (t : ℝ) : PlaneMap := if ht : t ∈ Icc (0 : ℝ) 1 then squeezeEquiv ht else Equiv.refl ℂ
  have hH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : H t = squeezeEquiv ht := dif_pos ht
  refine ⟨H, 1, ?_, hH 1 (by norm_num), ?_, ?_⟩
  · rw [hH 0 (by norm_num)]
    ext z
    change scale 0 (radiusSq z) • z = z
    simp [scale]
  · apply smooth_squeeze.contDiffOn.congr
    intro p hp
    rw [hH p.1 hp.1]
    rfl
  · intro t ht
    rw [hH t ht]
    refine ⟨smooth_squeeze_inv ht, fun z hz => ?_⟩
    change scale t (radiusSq z) • z = z
    rw [scale_eq_one (by rw [radiusSq_eq]; nlinarith), one_smul]


private lemma smooth_slices {f : PlaneMap} (hf : IsCompactlyIsotopic f) :
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm := by
  obtain ⟨H, R, h0, h1, hs, ht⟩ := hf
  have htime : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  rw [← h1]
  refine ⟨?_, (ht 1 htime).1⟩
  rw [← contDiffOn_univ]
  exact hs.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
    (fun z _ => ⟨htime, mem_univ z⟩)

private lemma hasDerivAt_radial (ρ : ℂ → ℝ) (hρ : Differentiable ℝ ρ)
    (z : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ρ (t • z)) (fderiv ℝ ρ (s • z) z) s := by
  exact (hρ _).hasFDerivAt.comp_hasDerivAt s
    (by simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const z)

private lemma high_radial_decreases (ρ : ℂ → ℝ) (hρ : Differentiable ℝ ρ)
    {a : ℝ} (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → a ≤ ρ z → 0 < fderiv ℝ ρ z z)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hc : a ≤ ρ (s • z)) : ρ (s • z) < ρ z := by
  obtain ⟨b, hb, hmax⟩ := (isCompact_Icc : IsCompact (Icc s 1)).exists_isMaxOn
    ⟨s, le_rfl, hs'.le⟩
    ((hρ.continuous.comp (continuous_id.smul continuous_const)).continuousOn)
  have hm : a ≤ ρ (b • z) := hc.trans (hmax (show s ∈ Icc s 1 from ⟨le_rfl, hs'.le⟩))
  have hb₀ : 0 < b := hs.trans_le hb.1
  have hp : 0 < fderiv ℝ ρ (b • z) (b • z) := ha _ (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb₀]
    exact (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg z)).trans (by simpa using hz)) hm
  have hp' : 0 < fderiv ℝ ρ (b • z) z := by
    rw [map_smul, smul_eq_mul] at hp
    exact pos_of_mul_pos_right hp hb₀.le
  have atRight {v : ℝ} (hv : v ∈ Icc s 1) (hv' : v < 1)
      (hmax' : IsMaxOn (fun u : ℝ => ρ (u • z)) (Icc s 1) v)
      (hd : 0 < fderiv ℝ ρ (v • z) z) : False := by
    have ht : 1 - v ∈ posTangentConeAt (Icc s 1) v :=
      sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Icc s 1).segment_subset hv ⟨hs'.le, le_rfl⟩)
    have hnp := hmax'.localize.hasFDerivWithinAt_nonpos
      (hasDerivAt_radial ρ hρ z v).hasFDerivAt.hasFDerivWithinAt ht
    exact (not_lt_of_ge hnp) (by
      change 0 < (1 - v) * fderiv ℝ ρ (v • z) z
      positivity)
  have hb_eq : b = 1 := le_antisymm hb.2 (le_of_not_gt fun hh => atRight hb hh hmax hp')
  subst b
  have hle : ρ (s • z) ≤ ρ z := by
    simpa using hmax (show s ∈ Icc s 1 from ⟨le_rfl, hs'.le⟩)
  refine lt_of_le_of_ne hle fun he => ?_
  have hm' : IsMaxOn (fun u : ℝ => ρ (u • z)) (Icc s 1) s := fun v hv => by
    change ρ (v • z) ≤ ρ (s • z)
    rw [he]
    simpa using hmax hv
  have hp'' := ha (s • z) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_right hs'.le (norm_nonneg z)).trans (by simpa using hz)) hc
  rw [map_smul, smul_eq_mul] at hp''
  exact atRight ⟨le_rfl, hs'.le⟩ hs' hm' (pos_of_mul_pos_right hp'' hs.le)

private lemma squeeze_traps (h : PlaneMap) (hh : IsCompactlyIsotopic h) :
    ∃ t : ℝ,
      (∀ z : ℂ, radiusSq (h.symm z) < t → radiusSq (h.symm (squeeze 1 z)) < t) ∧
      ∃ q : ℂ, t < radiusSq (h.symm q) ∧ radiusSq (h.symm (squeeze 1 q)) < t := by
  let ρ (z : ℂ) := radiusSq (h.symm z)
  have hρ : ContDiff ℝ ∞ ρ := smooth_radiusSq.comp (smooth_slices hh).2
  have hd := hρ.differentiable (by simp)
  let B := closedBall (0 : ℂ) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨p, hp, hmax⟩ := hB.exists_isMaxOn
    ⟨0, by simp [B]⟩ hρ.continuous.continuousOn
  let M := ρ p
  have hM : 0 < M := by
    have h0 : ∃ z ∈ B, h.symm z ≠ 0 := by
      by_contra! he
      have eq := h.symm.injective ((he 0 (by simp [B])).trans (he 1 (by simp [B])).symm)
      exact zero_ne_one eq
    obtain ⟨z, hz, hn⟩ := h0
    have hpos : 0 < ρ z := by
      change 0 < radiusSq (h.symm z)
      rw [radiusSq_eq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hn)
    exact hpos.trans_le (hmax hz)
  have hposAt {q : ℂ} (hq : q ∈ B) (hMq : M ≤ ρ q) : 0 < fderiv ℝ ρ q q := by
    have hmaxq : IsMaxOn ρ B q := fun z hz => (hmax hz).trans hMq
    let L := fderiv ℝ ρ q
    have hL : L ≠ 0 := by
      intro he
      let c (r : ℝ) := h (r • h.symm q)
      have hc : DifferentiableAt ℝ c 1 := ((smooth_slices hh).1.differentiable (by simp) _).comp
        _ ((differentiableAt_id.smul_const (h.symm q)))
      have hc1 : c 1 = q := by simp [c]
      have h₁ : HasFDerivAt ρ L (c 1) := by rw [hc1]; exact (hd q).hasFDerivAt
      have h₂ := h₁.comp_hasDerivAt 1 hc.hasDerivAt
      have e : (fun r => ρ (c r)) = fun r : ℝ => r ^ 2 * ρ q := by
        funext r
        simp [ρ, c, radiusSq_eq, Real.norm_eq_abs, mul_pow, sq_abs]
      change HasDerivAt (fun r => ρ (c r)) _ _ at h₂
      rw [e, he, zero_apply] at h₂
      have h₃ : HasDerivAt (fun r : ℝ => r ^ 2 * ρ q) (2 * ρ q) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (ρ q)
      have := h₂.unique h₃
      linarith
    have hle (y : ℂ) (hy : y ∈ B) : L y ≤ L q := by
      have ht : y - q ∈ posTangentConeAt B q :=
        sub_mem_posTangentConeAt_of_segment_subset
          ((convex_closedBall (0 : ℂ) 1).segment_subset hq hy)
      have hnp := hmaxq.localize.hasFDerivWithinAt_nonpos
        (hd q).hasFDerivAt.hasFDerivWithinAt ht
      change L (y - q) ≤ 0 at hnp
      rwa [map_sub, sub_nonpos] at hnp
    have hne : ∃ y : ℂ, L y ≠ 0 := by
      by_contra! hzero
      exact hL (ContinuousLinearMap.ext fun y => hzero y)
    obtain ⟨y, hy⟩ := hne
    have hscaled (v : ℂ) (hv : 0 < L v) : 0 < L q := by
      let r := (1 + ‖v‖)⁻¹
      have hr : 0 < r := by dsimp [r]; positivity
      have hm : r • v ∈ B := by
        rw [show r • v ∈ B ↔ ‖r • v‖ ≤ 1 by simp [B], norm_smul,
          Real.norm_eq_abs, abs_of_pos hr]
        dsimp [r]
        rw [inv_mul_eq_div, div_le_one (by positivity)]
        linarith
      exact (show 0 < L (r • v) by rw [map_smul, smul_eq_mul]; positivity).trans_le (hle _ hm)
    rcases lt_or_gt_of_ne hy with hn | hp
    · exact hscaled (-y) (by rw [map_neg]; linarith)
    · exact hscaled y hp
  let bad := B ∩ {z | fderiv ℝ ρ z z ≤ 0}
  have hbad : IsCompact bad := hB.inter_right
    (isClosed_le ((hρ.continuous_fderiv (by simp)).clm_apply continuous_id) continuous_const)
  obtain ⟨a, haM, ha⟩ : ∃ a < M, ∀ z : ℂ, ‖z‖ ≤ 1 → a ≤ ρ z →
      0 < fderiv ℝ ρ z z := by
    by_cases hn : bad.Nonempty
    · obtain ⟨b, hb, hm⟩ := hbad.exists_isMaxOn hn hρ.continuous.continuousOn
      have hMb : ρ b < M := lt_of_not_ge fun h => (not_lt_of_ge hb.2) (hposAt hb.1 h)
      refine ⟨(ρ b + M) / 2, by linarith, fun z hz hza => ?_⟩
      by_contra! h
      have hzbad : z ∈ bad := ⟨by simpa [B] using hz, h⟩
      have hle : ρ z ≤ ρ b := hm hzbad
      linarith
    · exact ⟨M - 1, by linarith, fun z hz _ => lt_of_not_ge fun h =>
        hn ⟨z, by simpa [B] using hz, h⟩⟩
  have hthreshold : max a 0 < M := max_lt haM hM
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      max a 0 < ρ (r • p) ∧ 0 < r := by
    have hc : Continuous (fun r : ℝ => ρ (r • p)) :=
      hρ.continuous.comp (continuous_id.smul continuous_const)
    have hpoint : max a 0 < ρ ((1 : ℝ) • p) := by simpa only [one_smul, M] using hthreshold
    have he : ∀ᶠ r in 𝓝 (1 : ℝ), max a 0 < ρ (r • p) :=
      hc.continuousAt (lt_mem_nhds hpoint)
    exact (he.and (lt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Iio (1 : ℝ) := self_mem_nhdsWithin
  obtain ⟨r, hlt, hq, hr⟩ := (hmem.and hnear).exists
  change r < 1 at hlt
  let q := r • p
  have hqnorm : ‖q‖ < 1 := by
    rw [show ‖q‖ = r * ‖p‖ by simp [q, Real.norm_eq_abs, abs_of_pos hr]]
    exact (mul_le_mul_of_nonneg_left (by simpa [B] using hp) hr.le).trans_lt (by simpa using hlt)
  have hs (z : ℂ) : 0 < scale 1 (radiusSq z) :=
    lt_of_lt_of_le (by norm_num) (scale_bounds (by norm_num) _).1
  have hs' {z : ℂ} (hz : ‖z‖ < 1) : scale 1 (radiusSq z) < 1 := by
    have hh : 0 < Real.smoothTransition (1 - radiusSq z) := Real.smoothTransition.pos_of_pos
      (by rw [radiusSq_eq]; nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz.le)])
    simp [scale]
    linarith
  have hfq : ρ (squeeze 1 q) < ρ q := by
    by_cases ht : a ≤ ρ (squeeze 1 q)
    · exact high_radial_decreases ρ hd ha hqnorm.le (hs q) (hs' hqnorm) ht
    · linarith [le_max_left a 0]
  let u := (max a (ρ (squeeze 1 q)) + ρ q) / 2
  have hu : max a (ρ (squeeze 1 q)) < ρ q := max_lt (lt_of_le_of_lt (le_max_left _ _) hq) hfq
  refine ⟨u, ?_, q, ?_, ?_⟩
  · intro z hz
    by_cases hb : ‖z‖ < 1
    · by_contra! hn
      have h' : a ≤ ρ (squeeze 1 z) := by dsimp [u] at hn; linarith [le_max_left a (ρ (squeeze 1 q))]
      exact (not_lt_of_ge (hz.le.trans hn))
        (high_radial_decreases ρ hd ha hb.le (hs z) (hs' hb) h')
    · change ρ (scale 1 (radiusSq z) • z) < u
      rw [scale_eq_one (by rw [radiusSq_eq]; have := le_of_not_gt hb; nlinarith), one_smul]
      exact hz
  · dsimp [u]; linarith
  · dsimp [u]; linarith [le_max_right a (ρ (squeeze 1 q))]


private lemma dist_rotate {x y : ℂ} (h : ‖x‖ = ‖y‖) (t : ℝ) :
    dist (rotate t x) (rotate t y) = dist x y := by
  have hc : cutoff x = cutoff y := by simp [cutoff, radiusSq_eq, h]
  simp only [dist_eq_norm, rotate, hc, ← mul_sub, norm_mul]
  rw [Complex.norm_exp_I_mul_ofReal, one_mul]

private lemma rotate_returns (t : ℝ) (z : ℂ) {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U) :
    ∃ n : ℕ, 0 < n ∧ rotate ((n : ℝ) * t) z ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
  let x (n : ℕ) := rotate ((n : ℝ) * t) z
  have hx (n : ℕ) : x n ∈ sphere (0 : ℂ) ‖z‖ := by simp [x, norm_rotate]
  obtain ⟨a, ha, φ, hφ, hconv⟩ := (isCompact_sphere (0 : ℂ) ‖z‖).tendsto_subseq hx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv (ε / 2) (by positivity)
  let i := φ N
  let j := φ (N + 1)
  have hij : i < j := hφ (by omega)
  have hdist : dist (x j) (x i) < ε := by
    have hi := hN N le_rfl
    have hj := hN (N + 1) (by omega)
    change dist (x i) a < ε / 2 at hi
    change dist (x j) a < ε / 2 at hj
    calc
      dist (x j) (x i) ≤ dist (x j) a + dist a (x i) := dist_triangle _ _ _
      _ < ε := by rw [dist_comm a]; linarith
  refine ⟨j - i, by omega, hball ?_⟩
  rw [mem_ball, ← dist_rotate (norm_rotate _ z) ((i : ℝ) * t), rotate_add]
  have hsum : (↑i : ℝ) * t + (↑(j - i) : ℝ) * t = ↑j * t := by
    rw [Nat.cast_sub hij.le]
    ring
  rwa [hsum]

private def direction (b : Bool) : ℝ := if b then 1 else -1

private lemma signed_apply (b : Bool) (z : ℂ) :
    signed (rotEquiv 1) b z = rotate (direction b) z := by cases b <;> rfl

private lemma conj_apply (h g : PlaneMap) (z : ℂ) :
    conjugate h g z = h (g (h.symm z)) := rfl

private lemma obstruction (h u k : PlaneMap) (hh : IsCompactlyIsotopic h)
    (hk : IsCompactlyIsotopic k)
    (hu : ∀ z, radiusSq (h.symm (u z)) = radiusSq (h.symm z))
    (b : Bool) : squeezeEquiv (by norm_num : (1 : ℝ) ∈ Icc 0 1) ≠
      u.trans (conjugate k (signed (rotEquiv 1) b)) := by
  intro he
  let ρ (z : ℂ) := radiusSq (h.symm z)
  obtain ⟨t, htrap, q, hq, hq'⟩ := squeeze_traps h hh
  let V : Set ℂ := {z | t < ρ (k z)}
  have hV : IsOpen V := isOpen_lt continuous_const
    ((smooth_radiusSq.comp ((smooth_slices hh).2.comp (smooth_slices hk).1)).continuous)
  let z := k.symm (u q)
  have hz : z ∈ V := by
    change t < radiusSq (h.symm (k (k.symm (u q))))
    rw [Equiv.apply_symm_apply, hu]
    exact hq
  have eq (x : ℂ) : k (rotate (direction b) (k.symm (u x))) = squeeze 1 x := by
    have hh' := (congrArg (fun e : PlaneMap => e x) he).symm
    change (conjugate k (signed (rotEquiv 1) b)) (u x) = squeeze 1 x at hh'
    simpa only [conj_apply, signed_apply] using hh'
  have step (y : ℂ) (hy : ρ y < t) : ρ (k (rotate (direction b) (k.symm y))) < t := by
    have hs : ρ (u.symm y) < t := by
      have hu' := hu (u.symm y)
      rw [Equiv.apply_symm_apply] at hu'
      simpa [ρ, ← hu'] using hy
    have e := eq (u.symm y)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    exact htrap (u.symm y) hs
  have horbit (n : ℕ) : ρ (k (rotate (((n + 1 : ℕ) : ℝ) * direction b) z)) < t := by
    induction n with
    | zero =>
      simpa [z, eq] using hq'
    | succ n ih =>
      have hh' := step _ ih
      rw [Equiv.symm_apply_apply, rotate_add] at hh'
      convert hh' using 4
      push_cast
      ring
  obtain ⟨n, hn, hr⟩ := rotate_returns (direction b) z hV hz
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  exact (not_lt_of_ge (horbit m).le) hr

private lemma id_isotopic : IsCompactlyIsotopic (Equiv.refl ℂ) := by
  exact ⟨fun _ => Equiv.refl ℂ, 1, rfl, rfl, contDiff_snd.contDiffOn,
    fun _ _ => ⟨contDiff_id, fun _ _ => rfl⟩⟩

private lemma rot_nontrivial : rotEquiv 1 ≠ Equiv.refl ℂ := by
  intro h
  let z : ℂ := 1 / 2
  have hz : z ≠ 0 := by norm_num [z]
  have hp : 0 < cutoff z := Real.smoothTransition.pos_of_pos (by
    rw [radiusSq_eq]; norm_num [z, norm_div])
  have he : Complex.exp (Complex.I * ↑(cutoff z)) = 1 := by
    have hv := congrArg (fun e : PlaneMap => e z) h
    change rotate 1 z = z at hv
    simp only [rotate, one_mul] at hv
    exact mul_right_cancel₀ hz (hv.trans (one_mul z).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have hval := congrArg Complex.im hn
  simp [Complex.mul_im] at hval
  have hπ := Real.pi_gt_three
  have hnp : 0 < n := by
    by_contra! hneg
    have hnn : (n : ℝ) ≤ 0 := by exact_mod_cast hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hnn (show 0 ≤ Real.pi by linarith)]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [Real.smoothTransition.le_one (1 - radiusSq z),
    mul_nonneg (sub_nonneg.mpr hn₁) (show 0 ≤ Real.pi by linarith),
    show cutoff z ≤ 1 from Real.smoothTransition.le_one _]

private theorem planar_example : type_of% @OMA.S_mo_275198.main := by
  let F := squeezeEquiv (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  refine ⟨F, rotEquiv 1, squeezeEquiv_isotopic, rotEquiv_isotopic, ?_, rot_nontrivial, ?_, ?_⟩
  · obtain ⟨t, _, q, hq, hq'⟩ := squeeze_traps (Equiv.refl ℂ) id_isotopic
    intro h
    have eq := congrArg (fun e : PlaneMap => e q) h
    change squeeze 1 q = q at eq
    rw [eq] at hq'
    exact (not_lt_of_ge hq.le) hq'
  · intro k hk b
    exact obstruction (Equiv.refl ℂ) (Equiv.refl ℂ) k id_isotopic hk (fun _ => rfl) b
  · intro h k hh hk b c
    apply obstruction h (conjugate h (signed (rotEquiv 1) b)) k hh hk _ c
    intro z
    rw [conj_apply, Equiv.symm_apply_apply, signed_apply]
    simp [radiusSq_eq, norm_rotate]

end
end OMA.Mo275198

/-- A compactly supported radial squeeze needs at least three signed conjugates
of the cutoff rotation. -/
theorem OMA.solution : type_of% @OMA.S_mo_275198.main :=
  OMA.Mo275198.planar_example
