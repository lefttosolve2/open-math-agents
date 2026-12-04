import OMAStatements.S_mo_486723

open Set Filter
open scoped ContDiff Matrix.Norms.Frobenius RealInnerProductSpace Topology
open OMA.S_mo_486723

namespace OMA

abbrev Etwo := Ambient 2
noncomputable abbrev eb := EuclideanSpace.basisFun (Fin 2) ℝ

lemma round_grad (p : Etwo) (c : ℝ) :
    gradient (fun q : Etwo => ‖q‖ ^ 2 - c) p = (2 : ℝ) • p := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : InnerProductSpace.toDual ℝ Etwo ((2 : ℝ) • p) = (2 : ℝ) • innerSL ℝ p := by
    ext v
    simp [innerSL_apply_apply]
  rw [h]
  simpa only [two_smul, two_nsmul] using (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const c

lemma round_normal (c : ℝ) :
    outwardNormal (fun q : Etwo => ‖q‖ ^ 2 - c) = fun p => ‖p‖⁻¹ • p := by
  funext p
  simp [outwardNormal, round_grad, norm_smul, smul_smul, mul_inv_rev]

lemma round_normal_deriv (c : ℝ) (p v : Etwo) (hp : p ≠ 0) (hv : inner ℝ p v = 0) :
    fderiv ℝ (outwardNormal (fun q : Etwo => ‖q‖ ^ 2 - c)) p v = ‖p‖⁻¹ • v := by
  rw [round_normal]
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hs := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hs
  have hi := (hasFDerivAt_inv hn).comp p hs
  have hd := (hi.smul (hasFDerivAt_id p)).fderiv
  rw [show fderiv ℝ (fun p : Etwo => ‖p‖⁻¹ • p) p = _ from hd]
  simp [hv, innerSL_apply_apply]

lemma round_form (p : Etwo) (hp : p ≠ 0) (c : ℝ) (i j : Fin 2) :
    secondFundamentalForm (fun q : Etwo => ‖q‖ ^ 2 - c) p i j =
      ‖p‖⁻¹ * (inner ℝ (eb i) (eb j) -
        inner ℝ (‖p‖⁻¹ • p) (eb i) * inner ℝ (‖p‖⁻¹ • p) (eb j)) := by
  let ν := outwardNormal (fun q : Etwo => ‖q‖ ^ 2 - c) p
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have he : ν = ‖p‖⁻¹ • p := congrFun (round_normal c) p
  have hν : ‖ν‖ = 1 := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)), inv_mul_cancel₀ hn]
  have ho : inner ℝ ν (eb i - inner ℝ ν (eb i) • ν) = 0 := by
    simp [inner_sub_right, real_inner_smul_right, hν]
  have ho' : inner ℝ p (eb i - inner ℝ ν (eb i) • ν) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (inv_ne_zero hn)
    rw [← real_inner_smul_left, ← he]
    exact ho
  change inner ℝ (fderiv ℝ (outwardNormal (fun q : Etwo => ‖q‖ ^ 2 - c)) p
    (eb i - inner ℝ ν (eb i) • ν)) (eb j) = _
  rw [round_normal_deriv c p _ hp ho']
  simp [inner_sub_left, real_inner_smul_left, ← he]

lemma round_trace (p : Etwo) (hp : p ≠ 0) (c : ℝ) :
    Matrix.trace (secondFundamentalForm (fun q : Etwo => ‖q‖ ^ 2 - c) p) = ‖p‖⁻¹ := by
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hν : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)), inv_mul_cancel₀ hn]
  have hs := eb.sum_sq_inner_left (‖p‖⁻¹ • p)
  simp only [hν, one_pow] at hs
  simp only [Matrix.trace, Matrix.diag, round_form p hp, eb.inner_eq_one, ← pow_two,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hs]
  norm_num

lemma round_velocity (p : Etwo) (hp : p ≠ 0) (c : ℝ) :
    curvatureVelocity (fun q : Etwo => ‖q‖ ^ 2 - c) p = -(‖p‖ ^ 2)⁻¹ • p := by
  rw [curvatureVelocity, round_trace p hp, round_normal, smul_smul]
  simp [pow_two, mul_inv_rev]

lemma round_norm (r c : ℝ) (hr : 0 < r) :
    ‖secondFundamentalForm (fun q : Etwo => ‖q‖ ^ 2 - c) (r • eb 0)‖ = r⁻¹ := by
  have hn : ‖r • eb 0‖ = r := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hp : r • eb 0 ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  have he : r⁻¹ • (r • eb 0) = eb 0 := by
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [Matrix.frobenius_norm_def]
  simp only [Fin.sum_univ_two, round_form _ hp, hn, he, eb.inner_eq_ite]
  norm_num [abs_of_pos hr, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le, Real.sqrt_sq (inv_nonneg.mpr hr.le)]

noncomputable def rr (t : ℝ) := Real.sqrt (1 - 2 * t)
noncomputable def rk (t : ℝ) := Metric.closedBall (0 : Etwo) (rr t)
noncomputable def rρ (t : ℝ) (p : Etwo) := ‖p‖ ^ 2 - (1 - 2 * t)
noncomputable def rx (t : ℝ) (p : Etwo) := rr t • p

lemma rr_pos {t : ℝ} (ht : t < 1 / 2) : 0 < rr t :=
  Real.sqrt_pos.2 (by linarith)

@[simp] lemma rr_zero : rr 0 = 1 := by norm_num [rr]

lemma rk_front {t : ℝ} (ht : t < 1 / 2) :
    frontier (rk t) = {p : Etwo | ‖p‖ = rr t} := by
  rw [rk, frontier_closedBall _ (rr_pos ht).ne']
  ext p
  simp

lemma rk_pt {t : ℝ} (ht : t < 1 / 2) : rr t • eb 0 ∈ frontier (rk t) := by
  rw [rk_front ht]
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos (rr_pos ht)]

lemma rk_geom {t : ℝ} (ht : t < 1 / 2) : IsSmoothConvexBody (rk t) (rρ t) := by
  have hr := rr_pos ht
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, interior_mono Metric.ball_subset_closedBall ?_⟩
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hr
  · exact (contDiff_norm_sq ℝ).sub contDiff_const
  · ext p
    change p ∈ Metric.closedBall 0 (rr t) ↔ ‖p‖ ^ 2 - (1 - 2 * t) ≤ 0
    rw [Metric.mem_closedBall, dist_zero_right, sub_nonpos, ← Real.sq_sqrt (show 0 ≤ 1 - 2 * t by linarith)]
    exact (sq_le_sq₀ (norm_nonneg _) hr.le).symm
  · intro p hp
    have hn : ‖p‖ = rr t := by rwa [rk_front ht] at hp
    have hne : p ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
    exact (round_grad p (1 - 2 * t)).trans_ne (smul_ne_zero (by norm_num) hne)

lemma rx_smooth : ContDiffOn ℝ ∞ (Function.uncurry rx) (Ico 0 (1/2) ×ˢ frontier (rk 0)) := by
  intro u hu
  apply ContDiffAt.contDiffWithinAt
  have hlin : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - 2 * t) u.1 := by fun_prop
  have h : ContDiffAt ℝ ∞ rr u.1 :=
    (Real.contDiffAt_sqrt (show 1 - 2 * u.1 ≠ 0 by linarith [hu.1.2])).comp u.1 hlin
  exact (h.comp u contDiffAt_fst).smul contDiffAt_snd

lemma rx_image {t : ℝ} (ht : t < 1 / 2) :
    rx t '' frontier (rk 0) = frontier (rk t) := by
  rw [rk_front (by norm_num : (0 : ℝ) < 1 / 2), rk_front ht, rr_zero]
  have hr := rr_pos ht
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change ‖q‖ = 1 at hq
    simp [rx, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hq]
  · intro hp
    change ‖p‖ = rr t at hp
    refine ⟨(rr t)⁻¹ • p, ?_, ?_⟩
    · simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hp, inv_mul_cancel₀ hr.ne']
    · simp [rx, smul_smul, mul_inv_cancel₀ hr.ne']

lemma rx_deriv {t : ℝ} (ht : t < 1 / 2) {x : Etwo} (hx : x ∈ frontier (rk 0)) :
    HasDerivAt (fun s => rx s x) (curvatureVelocity (rρ t) (rx t x)) t := by
  have hr := rr_pos ht
  have hx' : ‖x‖ = 1 := by rwa [rk_front (by norm_num : (0 : ℝ) < 1 / 2), rr_zero] at hx
  have hn : ‖rx t x‖ = rr t := by simp [rx, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx']
  have hne : rx t x ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  have ha : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
    have hh : HasDerivAt (fun s : ℝ => 1 - 2 * s) (0 - 2 * 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
    norm_num at hh ⊢
    exact hh
  have hb := (ha.sqrt (by linarith : 1 - 2 * t ≠ 0)).smul_const x
  change HasDerivAt (fun s => rx s x) ((-2 / (2 * rr t)) • x) t at hb
  change HasDerivAt (fun s => rx s x) (curvatureVelocity (fun q => ‖q‖ ^ 2 - (1 - 2 * t)) (rx t x)) t
  rw [round_velocity _ hne, hn, show rx t x = rr t • x from rfl, smul_smul]
  have he : -(rr t ^ 2)⁻¹ * rr t = -2 / (2 * rr t) := by field_simp [hr.ne']
  rwa [← he] at hb

noncomputable abbrev limitFilter := nhdsWithin (1 / 2 : ℝ) (Ico 0 (1 / 2))

lemma rr_limit : Tendsto rr limitFilter (𝓝 0) := by
  have h : Continuous rr := Real.continuous_sqrt.comp (by fun_prop : Continuous (fun t : ℝ => 1 - 2 * t))
  have hh := h.continuousAt (x := (1 / 2 : ℝ))
  have he : rr (1 / 2) = 0 := by norm_num [rr]
  rw [ContinuousAt, he] at hh
  exact hh.mono_left nhdsWithin_le_nhds

lemma rr_large (M : ℝ) : ∀ᶠ t in limitFilter, t ∈ Ico 0 (1 / 2) ∧ M < (rr t)⁻¹ := by
  let B := max M 0 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right M 0]
  have hMB : M < B := by dsimp [B]; linarith [le_max_left M 0]
  have hsmall : ∀ᶠ t in limitFilter, rr t < B⁻¹ := rr_limit.eventually (gt_mem_nhds (inv_pos.mpr hB))
  filter_upwards [hsmall, self_mem_nhdsWithin (a := (1 / 2 : ℝ)) (s := Ico 0 (1 / 2))] with t hs ht
  refine ⟨ht, hMB.trans ?_⟩
  simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hB) (rr_pos ht.2)).2 hs

lemma rr_hausdorff : Tendsto (fun t => Metric.hausdorffDist (frontier (rk t)) {(0 : Etwo)}) limitFilter (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rr_limit
    (Eventually.of_forall (fun _ => Metric.hausdorffDist_nonneg)) ?_
  filter_upwards [self_mem_nhdsWithin (a := (1 / 2 : ℝ)) (s := Ico 0 (1 / 2))] with t ht
  refine Metric.hausdorffDist_le_of_mem_dist (rr_pos ht.2).le ?_ ?_
  · intro p hp
    have h : ‖p‖ = rr t := by rwa [rk_front ht.2] at hp
    exact ⟨0, mem_singleton _, by rw [dist_zero_right, h]⟩
  · intro p hp
    have h := rk_pt ht.2
    have hn : ‖rr t • eb 0‖ = rr t := by rwa [rk_front ht.2] at h
    rw [mem_singleton_iff.mp hp]
    exact ⟨_, rk_pt ht.2, by rw [dist_zero_left, hn]⟩

lemma rr_flow : IsExtinguishingConvexMCF (1 / 2) rk rρ rx := by
  refine ⟨by norm_num, fun _ ht => rk_geom ht.2, rx_smooth, ?_, ?_, ?_, ⟨0, rr_hausdorff⟩, ?_⟩
  · intro x _
    simp [rx]
  · intro t ht
    refine ⟨rx_image ht.2, fun p => (rr t)⁻¹ • p, ?_, ?_⟩
    · exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : Etwo => (rr t)⁻¹)).smul contDiff_id).contDiffOn
    · intro p _
      simp [rx, smul_smul, inv_mul_cancel₀ (rr_pos ht.2).ne']
  · intro t ht x hx
    exact rx_deriv ht.2 hx
  · intro M
    filter_upwards [rr_large M] with t ht
    refine ⟨rr t • eb 0, rk_pt ht.1.2, ?_⟩
    change M < ‖secondFundamentalForm (fun q : Etwo => ‖q‖ ^ 2 - (1 - 2 * t)) (rr t • eb 0)‖
    rw [round_norm _ _ (rr_pos ht.1.2)]
    exact ht.2

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486723.main) := by
  intro h
  obtain ⟨η, F, hη, _, _, _, _, hagree⟩ := h 2 (1 / 2) rk rρ rx rr_flow
  have hc : IsCompact (rk 0) := isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hc.bddAbove_image hη.continuousOn.norm
  have : limitFilter.NeBot := by
    change (nhdsWithin (1 / 2 : ℝ) (Ico 0 (1 / 2))).NeBot
    rw [nhdsWithin_Ico_eq_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)]
    infer_instance
  obtain ⟨t, ht, hlarge⟩ := (rr_large B).exists
  let p := rr t • eb 0
  have hp : p ∈ frontier (rk t) := rk_pt ht.2
  have hn : ‖p‖ = rr t := by rwa [rk_front ht.2] at hp
  have hne : p ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (rr_pos ht.2).ne')
  obtain ⟨hmem, hv⟩ := hagree t ht p hp
  have hb : ‖η p‖ ≤ B := hB ⟨p, hmem, rfl⟩
  change η p = curvatureVelocity (fun q : Etwo => ‖q‖ ^ 2 - (1 - 2 * t)) p at hv
  rw [hv, round_velocity p hne, norm_smul, hn, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))] at hb
  have he : (rr t ^ 2)⁻¹ * rr t = (rr t)⁻¹ := by field_simp [(rr_pos ht.2).ne']
  rw [he] at hb
  exact (not_lt_of_ge hb) hlarge