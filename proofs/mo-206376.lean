import OMAStatements.S_mo_206376
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace OMA.P_mo_206376

open OMA.S_mo_206376 MeasureTheory Set Filter Topology

/-! ### Smooth flat-valley function `valley s = expNegInvGlue (s - 1) + expNegInvGlue (-s - 1)` -/

noncomputable def valley (s : ℝ) : ℝ :=
  expNegInvGlue (s - 1) + expNegInvGlue (-s - 1)

noncomputable def c₀ : ℝ := Real.exp (-1)

lemma c₀_pos : 0 < c₀ := Real.exp_pos (-1)

lemma contDiff_valley : ContDiff ℝ (⊤ : ℕ∞) valley :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (expNegInvGlue.contDiff.comp (contDiff_id.neg.sub contDiff_const))

lemma valley_nonneg (s : ℝ) : 0 ≤ valley s :=
  add_nonneg (by unfold expNegInvGlue; split_ifs <;> positivity)
    (by unfold expNegInvGlue; split_ifs <;> positivity)

lemma valley_neg (s : ℝ) : valley (-s) = valley s := by
  unfold valley; rw [neg_neg, add_comm]

lemma valley_eq_zero_of_abs_le {s : ℝ} (hs : |s| ≤ 1) : valley s = 0 := by
  rw [abs_le] at hs
  simp [valley, expNegInvGlue.zero_of_nonpos (by linarith : s - 1 ≤ 0),
    expNegInvGlue.zero_of_nonpos (by linarith : -s - 1 ≤ 0)]

lemma valley_eq_pos_of_gt {s : ℝ} (hs : 1 < s) : valley s = Real.exp (-(s - 1)⁻¹) := by
  have h1 : expNegInvGlue (s - 1) = Real.exp (-(s - 1)⁻¹) := if_neg (by linarith)
  have h2 : expNegInvGlue (-s - 1) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  simp [valley, h1, h2]

lemma valley_pos_iff {s : ℝ} : 0 < valley s ↔ 1 < |s| := by
  constructor
  · intro h; by_contra hle; push Not at hle
    exact lt_irrefl (0 : ℝ) (valley_eq_zero_of_abs_le hle ▸ h)
  · intro h
    rcases lt_abs.mp h with h1 | h1
    · rw [valley_eq_pos_of_gt h1]; exact Real.exp_pos _
    · rw [← valley_neg, valley_eq_pos_of_gt (by linarith)]; exact Real.exp_pos _

lemma valley_two : valley 2 = c₀ := by
  rw [valley_eq_pos_of_gt (by norm_num : (1 : ℝ) < 2)]
  norm_num [c₀]

lemma valley_neg_two : valley (-2) = c₀ := by
  rw [valley_neg, valley_two]

lemma valley_strictMonoOn : StrictMonoOn valley (Ici 1) := by
  intro a (ha : 1 ≤ a) b (hb : 1 ≤ b) hab
  have hb1 : 1 < b := lt_of_le_of_lt ha hab
  rw [valley_eq_pos_of_gt hb1]
  rcases eq_or_lt_of_le ha with rfl | ha1
  · rw [valley_eq_zero_of_abs_le (by norm_num)]; exact Real.exp_pos _
  · rw [valley_eq_pos_of_gt ha1]
    apply Real.exp_lt_exp.mpr
    apply neg_lt_neg
    exact inv_strictAnti₀ (by linarith) (by linarith)

lemma valley_scale_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) :
    valley (r * s) ≤ valley s := by
  wlog hs : 0 ≤ s generalizing s
  · have heq : r * s = -(r * (-s)) := by ring
    rw [heq, valley_neg, ← valley_neg s]
    exact this (-s) (by linarith)
  have hrs : r * s ≤ s := mul_le_of_le_one_left hs hr1
  by_cases h1 : 1 ≤ r * s
  · rcases eq_or_lt_of_le hrs with heq | hlt
    · rw [heq]
    · exact (valley_strictMonoOn (show (1 : ℝ) ≤ r * s from h1) (show (1 : ℝ) ≤ s by linarith) hlt).le
  · rw [valley_eq_zero_of_abs_le (abs_le.mpr ⟨by nlinarith, by linarith⟩)]
    exact valley_nonneg s

lemma valley_scale_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {s : ℝ} (hs : 0 < valley s) :
    valley (r * s) < valley s := by
  have habs : 1 < |s| := valley_pos_iff.mp hs
  have h1 : |r * s| = r * |s| := by rw [abs_mul, abs_of_nonneg hr0]
  have hval : ∀ t : ℝ, valley t = valley |t| := fun t => by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, valley_neg]
  rw [hval (r * s), hval s, h1]
  by_cases hle : r * |s| ≤ 1
  · have hnn : 0 ≤ r * |s| := by positivity
    rw [valley_eq_zero_of_abs_le (abs_le.mpr ⟨by linarith, hle⟩)]
    exact hval s ▸ hs
  · push Not at hle
    exact valley_strictMonoOn hle.le habs.le (mul_lt_of_lt_one_left (by positivity) hr1)

lemma valley_lt_c₀_iff {s : ℝ} : valley s < c₀ ↔ |s| < 2 := by
  have hval : valley s = valley |s| := by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, valley_neg]
  rw [hval, ← valley_two]
  constructor
  · intro h; by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact lt_irrefl _ (heq ▸ h)
    · exact lt_irrefl _ (lt_trans h (valley_strictMonoOn (show (1 : ℝ) ≤ 2 by norm_num) (show (1 : ℝ) ≤ |s| by linarith) hlt))
  · intro h
    by_cases h1 : |s| ≤ 1
    · rw [valley_eq_zero_of_abs_le (by rwa [abs_abs])]; exact valley_two.symm ▸ c₀_pos
    · push Not at h1
      exact valley_strictMonoOn h1.le (by norm_num) h

lemma valley_eq_c₀_iff {s : ℝ} : valley s = c₀ ↔ |s| = 2 := by
  constructor
  · intro h
    rcases lt_trichotomy |s| 2 with hlt | heq | hgt
    · exact absurd h (ne_of_lt (valley_lt_c₀_iff.mpr hlt))
    · exact heq
    · have hv : valley s = valley |s| := by
        rcases le_total 0 s with hs | hs
        · rw [abs_of_nonneg hs]
        · rw [abs_of_nonpos hs, valley_neg]
      have : c₀ < valley s := by
        rw [hv, ← valley_two]
        exact valley_strictMonoOn (show (1 : ℝ) ≤ 2 by norm_num) (show (1 : ℝ) ≤ |s| by linarith) hgt
      linarith
  · intro h
    rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
    · exact valley_two
    · exact valley_neg_two

lemma hasDerivAt_valley_pos {s : ℝ} (hs : 1 < s) :
    HasDerivAt valley (Real.exp (-(s - 1)⁻¹) / (s - 1) ^ 2) s := by
  have heq : valley =ᶠ[𝓝 s] fun u => Real.exp (-(u - 1)⁻¹) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu using valley_eq_pos_of_gt hu
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h2 : HasDerivAt (fun u : ℝ => (u - 1)⁻¹) (-((s - 1) ^ 2)⁻¹) s :=
    (hasDerivAt_inv (by linarith : s - 1 ≠ 0)).comp s ((hasDerivAt_id s).sub_const 1) |>
      fun h => by simpa [Function.comp_def] using h
  have h3 := h2.neg.exp
  simpa [div_eq_mul_inv] using h3

lemma deriv_valley_ne_zero {s : ℝ} (hs : 0 < valley s) : deriv valley s ≠ 0 := by
  rcases lt_abs.mp (valley_pos_iff.mp hs) with h1 | h1
  · rw [(hasDerivAt_valley_pos h1).deriv]
    exact div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 (by linarith))
  · have hpos := hasDerivAt_valley_pos (by linarith : 1 < -s)
    have hneg : HasDerivAt (fun u => valley (-u))
        (-(Real.exp (-(-s - 1)⁻¹) / (-s - 1) ^ 2)) s := by
      simpa [Function.comp_def] using hpos.comp s (hasDerivAt_id s).neg
    have hneg' : HasDerivAt valley (-(Real.exp (-(-s - 1)⁻¹) / (-s - 1) ^ 2)) s := by
      simpa only [valley_neg] using hneg
    rw [hneg'.deriv]
    exact neg_ne_zero.mpr (div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 (by linarith)))

/-! ### Explicit smooth 2D spatial domain `Ω₀`, outer normal `ν₀`, and 3D subdomain `D₀` -/

noncomputable def coord (i : Fin 2) : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj i

noncomputable def phiOm (x : Space 2) : ℝ :=
  valley (x.ofLp 0) + valley (x.ofLp 1) - c₀

noncomputable def Om0 : Set (Space 2) := {x | phiOm x < 0}

lemma contDiff_phiOm : ContDiff ℝ (⊤ : ℕ∞) phiOm :=
  ((contDiff_valley.comp (coord 0).contDiff).add
    (contDiff_valley.comp (coord 1).contDiff)).sub contDiff_const

lemma hasFDerivAt_phiOm (x : Space 2) :
    HasFDerivAt phiOm
      (deriv valley (x.ofLp 0) • (coord 0) + deriv valley (x.ofLp 1) • (coord 1)) x := by
  have h0 : HasFDerivAt (fun y : Space 2 => valley (y.ofLp 0))
      (deriv valley (x.ofLp 0) • coord 0) x :=
    HasDerivAt.comp_hasFDerivAt (f := coord 0) x
      (contDiff_valley.differentiable (by simp) (x.ofLp 0)).hasDerivAt (coord 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Space 2 => valley (y.ofLp 1))
      (deriv valley (x.ofLp 1) • coord 1) x :=
    HasDerivAt.comp_hasFDerivAt (f := coord 1) x
      (contDiff_valley.differentiable (by simp) (x.ofLp 1)).hasDerivAt (coord 1).hasFDerivAt
  exact (h0.add h1).sub_const c₀

noncomputable def gradPhiOm (x : Space 2) : Space 2 :=
  WithLp.toLp 2 (fun i : Fin 2 => deriv valley (x.ofLp i))

lemma fderiv_phiOm_eq_inner (x w : Space 2) :
    fderiv ℝ phiOm x w = @inner ℝ (Space 2) _ (gradPhiOm x) w := by
  rw [(hasFDerivAt_phiOm x).fderiv]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [gradPhiOm, coord, mul_comm]

lemma gradPhiOm_ne_zero {x : Space 2} (hx : phiOm x = 0) : gradPhiOm x ≠ 0 := by
  have hsum : valley (x.ofLp 0) + valley (x.ofLp 1) = c₀ := by unfold phiOm at hx; linarith
  have hpos : 0 < valley (x.ofLp 0) ∨ 0 < valley (x.ofLp 1) := by
    by_contra h; push Not at h
    have := c₀_pos
    have h0 := valley_nonneg (x.ofLp 0)
    have h1 := valley_nonneg (x.ofLp 1)
    linarith
  intro hzero
  rcases hpos with hp | hp
  · exact deriv_valley_ne_zero hp (by simpa [gradPhiOm] using congrArg (fun v => v.ofLp 0) hzero)
  · exact deriv_valley_ne_zero hp (by simpa [gradPhiOm] using congrArg (fun v => v.ofLp 1) hzero)

lemma isOpen_Om0 : IsOpen Om0 := isOpen_lt contDiff_phiOm.continuous continuous_const

lemma zero_mem_Om0 : (0 : Space 2) ∈ Om0 := by
  change phiOm 0 < 0
  simp [phiOm, valley_eq_zero_of_abs_le (by norm_num : |(0 : ℝ)| ≤ 1), c₀_pos]

lemma starConvex_Om0 : StarConvex ℝ (0 : Space 2) Om0 := by
  intro x (hx : phiOm x < 0) a b ha hb hab
  simp only [smul_zero, zero_add]
  have hb1 : b ≤ 1 := by linarith
  change phiOm (b • x) < 0
  have h0 : valley ((b • x).ofLp 0) ≤ valley (x.ofLp 0) := valley_scale_le hb hb1 (x.ofLp 0)
  have h1 : valley ((b • x).ofLp 1) ≤ valley (x.ofLp 1) := valley_scale_le hb hb1 (x.ofLp 1)
  unfold phiOm at hx ⊢; linarith

lemma frontier_Om0 : frontier Om0 = {x | phiOm x = 0} := by
  ext x; constructor
  · intro hx
    have hle : phiOm x ≤ 0 :=
      mem_closure_iff_seq_limit.mp hx.1 |> fun ⟨u, hu, hut⟩ =>
        le_of_tendsto (contDiff_phiOm.continuous.continuousAt.tendsto.comp hut)
          (Eventually.of_forall fun m => le_of_lt (hu m))
    have hge : 0 ≤ phiOm x := by
      have hnot : x ∉ Om0 := fun hmem => hx.2 (isOpen_Om0.interior_eq.symm ▸ hmem)
      exact not_lt.mp (show ¬ phiOm x < 0 from hnot)
    exact le_antisymm hle hge
  · intro (hx : phiOm x = 0)
    rw [frontier, isOpen_Om0.interior_eq]
    refine ⟨mem_closure_iff_seq_limit.mpr ?_, fun (hlt : phiOm x < 0) => by linarith⟩
    refine ⟨fun m : ℕ => (1 - (1 : ℝ) / ((m : ℝ) + 2)) • x, fun m => ?_, ?_⟩
    · let r : ℝ := 1 - 1 / ((m : ℝ) + 2)
      have hr0 : 0 ≤ r := by
        have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
        linarith
      have hr1 : r < 1 := by simp [r]; positivity
      change phiOm (r • x) < 0
      have hsum : valley (x.ofLp 0) + valley (x.ofLp 1) = c₀ := by unfold phiOm at hx; linarith
      have h0 := valley_scale_le hr0 hr1.le (x.ofLp 0)
      have h1 := valley_scale_le hr0 hr1.le (x.ofLp 1)
      have hr0x : (r • x).ofLp 0 = r * x.ofLp 0 := rfl
      have hr1x : (r • x).ofLp 1 = r * x.ofLp 1 := rfl
      unfold phiOm; rw [hr0x, hr1x]
      by_cases hp : 0 < valley (x.ofLp 0)
      · linarith [valley_scale_lt hr0 hr1 hp]
      · have hp1 : 0 < valley (x.ofLp 1) := by linarith [c₀_pos, valley_nonneg (x.ofLp 0)]
        linarith [valley_scale_lt hr0 hr1 hp1]
    · have ht : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h1 : (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) =
            fun m : ℕ => (1 : ℝ) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by ext m; push_cast; ring
        rw [h1]; simpa using tendsto_const_nhds.sub h0
      simpa using ht.smul_const x

lemma isConnected_of_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {s : Set E} (hs : StarConvex ℝ x s) (hx : x ∈ s) : IsConnected s :=
  IsPathConnected.isConnected ⟨x, hx, fun {y} hy =>
    ⟨{ toFun := fun t : unitInterval => (1 - (t : ℝ)) • x + (t : ℝ) • y
       continuous_toFun :=
         ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
           (continuous_subtype_val.smul continuous_const)
       source' := by simp
       target' := by simp },
     fun t => hs hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩⟩

lemma isSmoothDomain_Om0 : IsSmoothDomain Om0 := by
  refine ⟨isOpen_Om0, ⟨0, zero_mem_Om0⟩, isConnected_of_starConvex starConvex_Om0 zero_mem_Om0,
    fun p hp => ⟨univ, phiOm, isOpen_univ, mem_univ p, contDiff_phiOm, ?_, ?_, ?_⟩⟩
  · intro hf
    have hne := gradPhiOm_ne_zero (by rwa [frontier_Om0] at hp)
    have h0 : @inner ℝ (Space 2) _ (gradPhiOm p) (gradPhiOm p) = 0 := by
      rw [← fderiv_phiOm_eq_inner, hf]; rfl
    exact hne (inner_self_eq_zero.mp h0)
  · ext z; simp [Om0]
  · simp [frontier_Om0]

lemma isBounded_Om0 : Bornology.IsBounded Om0 := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Space 2)]
  refine ⟨4, fun x (hx : phiOm x < 0) => ?_⟩
  have h0 : |x.ofLp 0| < 2 := valley_lt_c₀_iff.mp (by
    unfold phiOm at hx; linarith [valley_nonneg (x.ofLp 1)])
  have h1 : |x.ofLp 1| < 2 := valley_lt_c₀_iff.mp (by
    unfold phiOm at hx; linarith [valley_nonneg (x.ofLp 0)])
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  rw [Fin.sum_univ_two]
  have : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 ≤ 16 := by
    simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

noncomputable def nu0 (x : Space 2) : Space 2 :=
  (‖gradPhiOm x‖)⁻¹ • gradPhiOm x

lemma isOuterUnitNormal_nu0 : IsOuterUnitNormal Om0 nu0 := by
  intro p hp
  have hp0 : phiOm p = 0 := by rwa [frontier_Om0] at hp
  have hgn : 0 < ‖gradPhiOm p‖ := norm_pos_iff.mpr (gradPhiOm_ne_zero hp0)
  have hnu_norm : ‖nu0 p‖ = 1 := by
    simp [nu0, norm_smul, inv_mul_cancel₀ hgn.ne']
  refine ⟨hnu_norm, fun V φ hV hpV hφ hset => ?_⟩
  have hφp : φ p = 0 := by
    have hge : 0 ≤ φ p := by
      by_contra hlt; push Not at hlt
      have : p ∈ Om0 ∩ V := by rw [hset]; exact ⟨hpV, hlt⟩
      exact (not_lt.mpr (le_of_eq hp0.symm)) this.1
    have hle : φ p ≤ 0 := by
      rcases mem_closure_iff_seq_limit.mp hp.1 with ⟨u, hu, hut⟩
      have hev : ∀ᶠ m in atTop, φ (u m) ≤ 0 := by
        filter_upwards [hut.eventually (hV.mem_nhds hpV)] with m hm
        have : u m ∈ {z ∈ V | φ z < 0} := hset ▸ ⟨hu m, hm⟩
        exact le_of_lt this.2
      exact le_of_tendsto (hφ.continuousAt.tendsto.comp hut) hev
    linarith
  let L := fderiv ℝ φ p
  have hneg : ∀ w : Space 2, @inner ℝ (Space 2) _ (nu0 p) w < 0 → L w ≤ 0 := by
    intro w hw
    have hfw : fderiv ℝ phiOm p w < 0 := by
      rw [fderiv_phiOm_eq_inner]
      have : @inner ℝ (Space 2) _ (nu0 p) w =
          (‖gradPhiOm p‖)⁻¹ * @inner ℝ (Space 2) _ (gradPhiOm p) w := by
        simp [nu0, real_inner_smul_left]
      rw [this] at hw
      exact neg_of_mul_neg_right hw (inv_nonneg.mpr hgn.le)
    have hγ0 : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hphi0 : HasFDerivAt phiOm (fderiv ℝ phiOm p) (p + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero, (hasFDerivAt_phiOm p).fderiv]; exact hasFDerivAt_phiOm p
    have hφ0 : HasFDerivAt φ L (p + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]; exact hφ.hasFDerivAt
    have hder_phi : HasDerivAt (fun s : ℝ => phiOm (p + s • w)) (fderiv ℝ phiOm p w) 0 := by
      simpa [Function.comp_def] using hphi0.comp_hasDerivAt 0 hγ0
    have hder_φ : HasDerivAt (fun s : ℝ => φ (p + s • w)) (L w) 0 := by
      simpa [Function.comp_def] using hφ0.comp_hasDerivAt 0 hγ0
    have hlt_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s⁻¹ * (phiOm (p + s • w) - phiOm p)) < 0 := by
      simpa [smul_eq_mul] using (hder_phi.tendsto_slope_zero_right).eventually (gt_mem_nhds hfw)
    have hV_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • w ∈ V := by
      have hc : Continuous (fun s : ℝ => p + s • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        |>.eventually (hV.mem_nhds (by simpa using hpV))
    have hslope_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * (φ (p + s • w) - φ p) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hlt_ev, hV_ev] with s (hs : 0 < s) h1 h2
      have hphi_s : phiOm (p + s • w) < 0 := by
        have : phiOm (p + s • w) - phiOm p < 0 := by
          by_contra hge; push Not at hge
          exact not_le_of_gt h1 (mul_nonneg (inv_nonneg.mpr hs.le) hge)
        linarith
      have hmem : p + s • w ∈ {z ∈ V | φ z < 0} := hset ▸ ⟨hphi_s, h2⟩
      rw [hφp, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) (le_of_lt hmem.2)
    refine le_of_tendsto hder_φ.tendsto_slope_zero_right ?_
    simpa [smul_eq_mul] using hslope_le
  have hnu_self : @inner ℝ (Space 2) _ (nu0 p) (nu0 p) = 1 := by
    rw [real_inner_self_eq_norm_sq, hnu_norm, one_pow]
  have horth : ∀ u : Space 2, @inner ℝ (Space 2) _ (nu0 p) u = 0 → L u ≤ 0 := by
    intro u hu
    have hseq : ∀ m : ℕ, L (u - ((1 : ℝ) / ((m : ℝ) + 1)) • nu0 p) ≤ 0 := fun m =>
      hneg _ (by
        rw [inner_sub_right, hu, inner_smul_right, hnu_self, mul_one, zero_sub, neg_lt_zero]
        positivity)
    have ht : Tendsto (fun m : ℕ => L u - ((1 : ℝ) / ((m : ℝ) + 1)) * L (nu0 p))
        atTop (𝓝 (L u - 0 * L (nu0 p))) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _)
    simpa using le_of_tendsto ht (Eventually.of_forall fun m => by
      simpa [map_sub, map_smul, smul_eq_mul] using hseq m)
  refine ⟨L (nu0 p), ?_, fun w => ?_⟩
  · have : L (-nu0 p) ≤ 0 := hneg (-nu0 p) (by rw [inner_neg_right, hnu_self]; norm_num)
    rw [map_neg] at this; linarith
  · let u : Space 2 := w - (@inner ℝ (Space 2) _ (nu0 p) w) • nu0 p
    have hu : @inner ℝ (Space 2) _ (nu0 p) u = 0 := by
      rw [inner_sub_right, inner_smul_right, hnu_self, mul_one, sub_self]
    have hLu : L u = 0 := le_antisymm (horth u hu)
      (by have := horth (-u) (by rw [inner_neg_right, hu, neg_zero]); rw [map_neg] at this; linarith)
    have : L w - (@inner ℝ (Space 2) _ (nu0 p) w) * L (nu0 p) = 0 := by
      simpa [u, map_sub, map_smul, smul_eq_mul] using hLu
    linarith

noncomputable def phiD (p : SpaceTime 2) : ℝ :=
  valley (p.1.ofLp 0) + valley (p.1.ofLp 1) + valley (p.2 - 2) - c₀

noncomputable def D0 : Set (SpaceTime 2) := {p | phiD p < 0}

lemma contDiff_phiD : ContDiff ℝ (⊤ : ℕ∞) phiD :=
  (((contDiff_valley.comp ((coord 0).contDiff.comp contDiff_fst)).add
    (contDiff_valley.comp ((coord 1).contDiff.comp contDiff_fst))).add
    (contDiff_valley.comp (contDiff_snd.sub contDiff_const))).sub contDiff_const

lemma isOpen_D0 : IsOpen D0 := isOpen_lt contDiff_phiD.continuous continuous_const

noncomputable def centerD : SpaceTime 2 := (0, 2)

lemma centerD_mem_D0 : centerD ∈ D0 := by
  change phiD centerD < 0
  simp [phiD, centerD, valley_eq_zero_of_abs_le (by norm_num : |(0 : ℝ)| ≤ 1), c₀_pos]

lemma starConvex_D0 : StarConvex ℝ centerD D0 := by
  intro p (hp : phiD p < 0) a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  change phiD (a • centerD + b • p) < 0
  have hx0 : (a • centerD + b • p).1.ofLp 0 = b * p.1.ofLp 0 := by simp [centerD]
  have hx1 : (a • centerD + b • p).1.ofLp 1 = b * p.1.ofLp 1 := by simp [centerD]
  have ht : (a • centerD + b • p).2 - 2 = b * (p.2 - 2) := by
    simp [centerD]; linarith
  unfold phiD at hp ⊢
  rw [hx0, hx1, ht]
  linarith [valley_scale_le hb hb1 (p.1.ofLp 0), valley_scale_le hb hb1 (p.1.ofLp 1),
    valley_scale_le hb hb1 (p.2 - 2)]

lemma frontier_D0 : frontier D0 = {p | phiD p = 0} := by
  ext p; constructor
  · intro hp
    have hle : phiD p ≤ 0 :=
      mem_closure_iff_seq_limit.mp hp.1 |> fun ⟨u, hu, hut⟩ =>
        le_of_tendsto (contDiff_phiD.continuous.continuousAt.tendsto.comp hut)
          (Eventually.of_forall fun m => le_of_lt (hu m))
    have hnot : p ∉ D0 := fun hmem => hp.2 (isOpen_D0.interior_eq.symm ▸ hmem)
    have hge : 0 ≤ phiD p := not_lt.mp (show ¬ phiD p < 0 from hnot)
    exact le_antisymm hle hge
  · intro (hp : phiD p = 0)
    rw [frontier, isOpen_D0.interior_eq]
    refine ⟨mem_closure_iff_seq_limit.mpr ?_, fun (hlt : phiD p < 0) => by linarith⟩
    let r : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
    refine ⟨fun m => centerD + r m • (p - centerD), fun m => ?_, ?_⟩
    · have hr0 : 0 ≤ r m := by
        have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
        simp only [r]; linarith
      have hr1 : r m < 1 := by simp [r]; positivity
      change phiD (centerD + r m • (p - centerD)) < 0
      have hx0 : (centerD + r m • (p - centerD)).1.ofLp 0 = r m * p.1.ofLp 0 := by simp [centerD]
      have hx1 : (centerD + r m • (p - centerD)).1.ofLp 1 = r m * p.1.ofLp 1 := by simp [centerD]
      have ht : (centerD + r m • (p - centerD)).2 - 2 = r m * (p.2 - 2) := by
        simp [centerD]
      have hsum : valley (p.1.ofLp 0) + valley (p.1.ofLp 1) + valley (p.2 - 2) = c₀ := by
        unfold phiD at hp; linarith
      have h0 := valley_scale_le hr0 hr1.le (p.1.ofLp 0)
      have h1 := valley_scale_le hr0 hr1.le (p.1.ofLp 1)
      have h2 := valley_scale_le hr0 hr1.le (p.2 - 2)
      unfold phiD; rw [hx0, hx1, ht]
      by_cases hp0 : 0 < valley (p.1.ofLp 0)
      · linarith [valley_scale_lt hr0 hr1 hp0]
      · by_cases hp1 : 0 < valley (p.1.ofLp 1)
        · linarith [valley_scale_lt hr0 hr1 hp1]
        · have hp2 : 0 < valley (p.2 - 2) := by
            linarith [c₀_pos, valley_nonneg (p.1.ofLp 0), valley_nonneg (p.1.ofLp 1)]
          linarith [valley_scale_lt hr0 hr1 hp2]
    · have ht : Tendsto r atTop (𝓝 1) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h1 : r = fun m : ℕ => (1 : ℝ) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
          ext m; simp only [r]; push_cast; ring
        rw [h1]; simpa using tendsto_const_nhds.sub h0
      have h1 := (ht.smul_const (p - centerD)).const_add centerD
      rwa [one_smul, add_sub_cancel] at h1

lemma fderiv_phiD_ne_zero {p : SpaceTime 2} (hp : phiD p = 0) : fderiv ℝ phiD p ≠ 0 := by
  have hsum : valley (p.1.ofLp 0) + valley (p.1.ofLp 1) + valley (p.2 - 2) = c₀ := by
    unfold phiD at hp; linarith
  have hdiff : DifferentiableAt ℝ phiD p := contDiff_phiD.differentiable (by simp) p
  intro hzero
  have hd0 : deriv valley (p.1.ofLp 0) = 0 := by
    let γ : ℝ → SpaceTime 2 := fun s => (p.1 + s • EuclideanSpace.single 0 1, p.2)
    have hγ : HasDerivAt γ (EuclideanSpace.single 0 1, 0) 0 := by
      simpa [γ] using (((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single 0 (1 : ℝ))).const_add p.1).prodMk (hasDerivAt_const 0 p.2)
    have hγ0 : HasFDerivAt phiD (fderiv ℝ phiD p) (γ 0) := by
      simp only [γ, zero_smul, add_zero]; exact hdiff.hasFDerivAt
    have hcomp : HasDerivAt (phiD ∘ γ) (fderiv ℝ phiD p (EuclideanSpace.single 0 1, 0)) 0 :=
      hγ0.comp_hasDerivAt 0 hγ
    have heq : phiD ∘ γ = fun s =>
        valley (p.1.ofLp 0 + s) + (valley (p.1.ofLp 1) + valley (p.2 - 2) - c₀) := by
      funext s; simp [γ, phiD]; ring
    have hv : HasDerivAt (phiD ∘ γ) (deriv valley (p.1.ofLp 0)) 0 := by
      rw [heq]
      have hdv : HasDerivAt valley (deriv valley (p.1.ofLp 0)) (p.1.ofLp 0 + 0) := by
        rw [add_zero]; exact (contDiff_valley.differentiable (by simp) (p.1.ofLp 0)).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ => p.1.ofLp 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p.1.ofLp 0)
      simpa using (HasDerivAt.comp (h := fun s : ℝ => p.1.ofLp 0 + s) 0 hdv hlin).add_const
        (valley (p.1.ofLp 1) + valley (p.2 - 2) - c₀)
    rw [hzero] at hcomp; simpa using hv.unique hcomp
  have hd1 : deriv valley (p.1.ofLp 1) = 0 := by
    let γ : ℝ → SpaceTime 2 := fun s => (p.1 + s • EuclideanSpace.single 1 1, p.2)
    have hγ : HasDerivAt γ (EuclideanSpace.single 1 1, 0) 0 := by
      simpa [γ] using (((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single 1 (1 : ℝ))).const_add p.1).prodMk (hasDerivAt_const 0 p.2)
    have hγ0 : HasFDerivAt phiD (fderiv ℝ phiD p) (γ 0) := by
      simp only [γ, zero_smul, add_zero]; exact hdiff.hasFDerivAt
    have hcomp : HasDerivAt (phiD ∘ γ) (fderiv ℝ phiD p (EuclideanSpace.single 1 1, 0)) 0 :=
      hγ0.comp_hasDerivAt 0 hγ
    have heq : phiD ∘ γ = fun s =>
        valley (p.1.ofLp 1 + s) + (valley (p.1.ofLp 0) + valley (p.2 - 2) - c₀) := by
      funext s; simp [γ, phiD]; ring
    have hv : HasDerivAt (phiD ∘ γ) (deriv valley (p.1.ofLp 1)) 0 := by
      rw [heq]
      have hdv : HasDerivAt valley (deriv valley (p.1.ofLp 1)) (p.1.ofLp 1 + 0) := by
        rw [add_zero]; exact (contDiff_valley.differentiable (by simp) (p.1.ofLp 1)).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ => p.1.ofLp 1 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p.1.ofLp 1)
      simpa using (HasDerivAt.comp (h := fun s : ℝ => p.1.ofLp 1 + s) 0 hdv hlin).add_const
        (valley (p.1.ofLp 0) + valley (p.2 - 2) - c₀)
    rw [hzero] at hcomp; simpa using hv.unique hcomp
  have hdt : deriv valley (p.2 - 2) = 0 := by
    let γ : ℝ → SpaceTime 2 := fun s => (p.1, p.2 + s)
    have hγ : HasDerivAt γ (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2)
    have hγ0 : HasFDerivAt phiD (fderiv ℝ phiD p) (γ 0) := by
      simp only [γ, add_zero]; exact hdiff.hasFDerivAt
    have hcomp : HasDerivAt (phiD ∘ γ) (fderiv ℝ phiD p (0, 1)) 0 :=
      hγ0.comp_hasDerivAt 0 hγ
    have heq : phiD ∘ γ = fun s =>
        valley ((p.2 - 2) + s) + (valley (p.1.ofLp 0) + valley (p.1.ofLp 1) - c₀) := by
      funext s; simp [γ, phiD, add_sub_right_comm]; ring
    have hv : HasDerivAt (phiD ∘ γ) (deriv valley (p.2 - 2)) 0 := by
      rw [heq]
      have hdv : HasDerivAt valley (deriv valley (p.2 - 2)) ((p.2 - 2) + 0) := by
        rw [add_zero]; exact (contDiff_valley.differentiable (by simp) (p.2 - 2)).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ => (p.2 - 2) + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p.2 - 2)
      simpa using (HasDerivAt.comp (h := fun s : ℝ => (p.2 - 2) + s) 0 hdv hlin).add_const
        (valley (p.1.ofLp 0) + valley (p.1.ofLp 1) - c₀)
    rw [hzero] at hcomp; simpa using hv.unique hcomp
  by_cases hp0 : 0 < valley (p.1.ofLp 0)
  · exact deriv_valley_ne_zero hp0 hd0
  · by_cases hp1 : 0 < valley (p.1.ofLp 1)
    · exact deriv_valley_ne_zero hp1 hd1
    · have hp2 : 0 < valley (p.2 - 2) := by
        linarith [c₀_pos, valley_nonneg (p.1.ofLp 0), valley_nonneg (p.1.ofLp 1)]
      exact deriv_valley_ne_zero hp2 hdt

lemma isSmoothDomain_D0 : IsSmoothDomain D0 := by
  refine ⟨isOpen_D0, ⟨centerD, centerD_mem_D0⟩,
    isConnected_of_starConvex starConvex_D0 centerD_mem_D0,
    fun p hp => ⟨univ, phiD, isOpen_univ, mem_univ p, contDiff_phiD,
      fderiv_phiD_ne_zero (by rwa [frontier_D0] at hp), ?_, ?_⟩⟩
  · ext z; simp [D0]
  · simp [frontier_D0]

lemma D0_subset_Q : D0 ⊆ Om0 ×ˢ Ioo (0 : ℝ) 4 := by
  intro p (hp : phiD p < 0)
  refine ⟨?_, ?_⟩
  · change phiOm p.1 < 0
    unfold phiD at hp; unfold phiOm; linarith [valley_nonneg (p.2 - 2)]
  · have ht : |p.2 - 2| < 2 := valley_lt_c₀_iff.mp (by
      unfold phiD at hp
      linarith [valley_nonneg (p.1.ofLp 0), valley_nonneg (p.1.ofLp 1)])
    rw [abs_lt] at ht; constructor <;> linarith

noncomputable def om0 : Set (Space 2) := Metric.ball 0 1

lemma om0_coords {x : Space 2} (hx : x ∈ om0) : |x.ofLp 0| < 1 ∧ |x.ofLp 1| < 1 := by
  rw [om0, Metric.mem_ball, dist_zero_right] at hx
  have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 < 1 := by
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    have h1 : ‖x‖ ^ 2 < 1 := by nlinarith
    rwa [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg (x.ofLp 1)], by nlinarith [sq_nonneg (x.ofLp 1)]⟩,
    abs_lt.mpr ⟨by nlinarith [sq_nonneg (x.ofLp 0)], by nlinarith [sq_nonneg (x.ofLp 0)]⟩⟩

lemma om0_props : IsOpen om0 ∧ om0.Nonempty ∧ IsConnected om0 ∧ om0 ⊆ Om0 ∧
    om0 ×ˢ ({0} : Set ℝ) ⊆ frontier D0 := by
  have hne : om0.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  refine ⟨Metric.isOpen_ball, hne, (convex_ball (0 : Space 2) 1).isConnected hne,
    fun x hx => ?_, fun p hp => ?_⟩
  · rcases om0_coords hx with ⟨h0, h1⟩
    change phiOm x < 0
    simp [phiOm, valley_eq_zero_of_abs_le h0.le, valley_eq_zero_of_abs_le h1.le, c₀_pos]
  · rcases om0_coords hp.1 with ⟨h0, h1⟩
    have ht : p.2 = 0 := hp.2
    rw [frontier_D0]; change phiD p = 0
    simp [phiD, ht, valley_eq_zero_of_abs_le h0.le, valley_eq_zero_of_abs_le h1.le,
      valley_neg_two]

noncomputable def Gamma0 : Set (Space 2) := {x | x.ofLp 0 = -2 ∧ |x.ofLp 1| < 1}

lemma Gamma0_props : IsSubboundary Om0 Gamma0 ∧
    Gamma0 ×ˢ Ioo (1 : ℝ) (4 - 1) ⊆ frontier D0 := by
  refine ⟨⟨⟨WithLp.toLp 2 ![-2, 0], by simp [Gamma0]⟩,
    {x | x.ofLp 0 < -1 ∧ |x.ofLp 1| < 1}, ?_, ?_⟩, fun p hp => ?_⟩
  · exact (isOpen_lt (coord 0).continuous continuous_const).inter
      (isOpen_lt (continuous_abs.comp (coord 1).continuous) continuous_const)
  · ext x; rw [mem_inter_iff, frontier_Om0]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨?_, by linarith, h1⟩
      change phiOm x = 0
      simp [phiOm, h0, valley_neg_two, valley_eq_zero_of_abs_le h1.le]
    · rintro ⟨hx : phiOm x = 0, h0, h1⟩
      have hv1 : valley (x.ofLp 1) = 0 := valley_eq_zero_of_abs_le h1.le
      have hv0 : valley (x.ofLp 0) = c₀ := by unfold phiOm at hx; linarith
      have habs : |x.ofLp 0| = 2 := valley_eq_c₀_iff.mp hv0
      rw [abs_of_neg (by linarith)] at habs
      exact ⟨by linarith, h1⟩
  · rcases hp with ⟨⟨h0, h1⟩, ht1, ht2⟩
    rw [frontier_D0]; change phiD p = 0
    have ht : |p.2 - 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simp [phiD, h0, valley_neg_two, valley_eq_zero_of_abs_le h1.le,
      valley_eq_zero_of_abs_le ht]

/-! ### Zero boundary data in `H^{3/2, 1}` and `H^{1/2, 1}` -/

lemma h12NormSqENN_zero : h12NormSqENN Gamma0 (0 : Space 2 → ℝ) = 0 := by
  simp [h12NormSqENN]

lemma h32NormSqENN_zero : h32NormSqENN Gamma0 (0 : Space 2 → ℝ) (0 : Space 2 → Space 2) = 0 := by
  simp [h32NormSqENN, h12NormSqENN]

noncomputable def zeroH121 : H121Data Om0 Gamma0 (Ioo (1 : ℝ) (4 - 1)) 0 where
  dt := 0
  memLp_g := MemLp.zero
  memLp_dt := MemLp.zero
  spatial_fin := by simp [h12NormSqENN]
  weak_dt := fun _ _ _ _ _ _ _ _ => by simp

noncomputable def zeroH321 : H321Data Om0 nu0 Gamma0 (Ioo (1 : ℝ) (4 - 1)) 0 where
  dtan := 0
  dt := 0
  memLp_g := MemLp.zero
  memLp_dtan := fun _ => MemLp.zero
  memLp_dt := MemLp.zero
  tangent := Eventually.of_forall fun _ => by simp
  spatial_fin := by simp [h32NormSqENN, h12NormSqENN]
  weak_dtan := fun _ _ _ _ _ _ _ _ _ => by simp
  weak_dt := fun _ _ _ _ _ _ _ _ => by simp

lemma h121Norm_zero : h121Norm zeroH121 = 0 := by
  simp [h121Norm, zeroH121, h12NormSqENN]

lemma h321Norm_zero : h321Norm zeroH321 = 0 := by
  simp [h321Norm, zeroH321, h32NormSqENN, h12NormSqENN]

/-! ### High-frequency initial data `u_{0,k}(x) = sin (k x_0)` violate the `L^2` trace bound -/

noncomputable def bump1 (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * s) * Real.smoothTransition (2 + 4 * s)

lemma contDiff_bump1 : ContDiff ℝ (⊤ : ℕ∞) bump1 :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

lemma bump1_nonneg (s : ℝ) : 0 ≤ bump1 s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bump1_le_one (s : ℝ) : bump1 s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

lemma bump1_eq_one {s : ℝ} (hs : |s| ≤ 1 / 4) : bump1 s = 1 := by
  rw [abs_le] at hs
  simp [bump1, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 4 * s),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + 4 * s)]

lemma bump1_eq_zero {s : ℝ} (hs : 1 / 2 ≤ |s|) : bump1 s = 0 := by
  rcases le_abs.mp hs with h | h
  · simp [bump1, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * s ≤ 0)]
  · simp [bump1, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + 4 * s ≤ 0)]

lemma hasCompactSupport_bump1 : HasCompactSupport bump1 :=
  HasCompactSupport.intro (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) fun s hs =>
    bump1_eq_zero (by
      by_contra hlt; push Not at hlt
      exact hs (abs_le.mp hlt.le))

lemma tsupport_bump1_subset : tsupport bump1 ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
  closure_minimal (fun s hs => by
    by_contra hnot
    refine hs (bump1_eq_zero ?_)
    by_contra hlt; push Not at hlt
    exact hnot (abs_le.mp hlt.le)) isClosed_Icc

lemma deriv_bump1_eq_zero_of_lt {s : ℝ} (hs : |s| < 1 / 4) : deriv bump1 s = 0 := by
  have heq : bump1 =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hs] with u hu
      using bump1_eq_one hu.le
  rw [heq.deriv_eq, deriv_const]

lemma deriv_bump1_eq_zero_of_gt {s : ℝ} (hs : 1 / 2 < |s|) : deriv bump1 s = 0 := by
  have heq : bump1 =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hs] with u hu
      using bump1_eq_zero hu.le
  rw [heq.deriv_eq, deriv_const]

/-- Positive-time derivative factor `θ_k(t) = if 0 < t then deriv bump1 (k^2 * t) else 0`,
smooth on all of `ℝ` and compactly supported in `[1 / (4 k^2), 1 / (2 k^2)] ⊂ (0, 1)`. -/
noncomputable def theta (k : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then deriv bump1 ((k : ℝ) ^ 2 * t) else 0

lemma contDiff_theta {k : ℕ} (hk : 1 ≤ k) : ContDiff ℝ (⊤ : ℕ∞) (theta k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ≤ 0
  · have hlt : t < 1 / (4 * (k : ℝ) ^ 2) := lt_of_le_of_lt ht (by positivity)
    have heq : theta k =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with u (hu : u < 1 / (4 * (k : ℝ) ^ 2))
      simp only [theta]
      split_ifs with hup
      · apply deriv_bump1_eq_zero_of_lt
        rw [abs_of_pos (mul_pos hkpos hup)]
        have : (k : ℝ) ^ 2 * u < (k : ℝ) ^ 2 * (1 / (4 * (k : ℝ) ^ 2)) :=
          mul_lt_mul_of_pos_left hu hkpos
        field_simp at this; linarith
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · push Not at ht
    have heq : theta k =ᶠ[𝓝 t] fun u => deriv bump1 ((k : ℝ) ^ 2 * u) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using if_pos hu
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => deriv bump1 ((k : ℝ) ^ 2 * u)) :=
      (contDiff_infty.mpr fun m => (contDiff_bump1.of_le
        (show ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) from
          WithTop.coe_le_coe.mpr le_top)).iterate_deriv' m 1).comp
        (contDiff_const.mul contDiff_id)
    exact hcd.contDiffAt.congr_of_eventuallyEq heq

lemma theta_eq_zero_outside {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : t ∉ Icc (1 / (4 * (k : ℝ) ^ 2)) (1 / (2 * (k : ℝ) ^ 2))) : theta k t = 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  simp only [theta]
  split_ifs with htp
  · by_cases h1 : t < 1 / (4 * (k : ℝ) ^ 2)
    · apply deriv_bump1_eq_zero_of_lt
      rw [abs_of_pos (mul_pos hkpos htp)]
      have := mul_lt_mul_of_pos_left h1 hkpos
      field_simp at this; linarith
    · have h2 : 1 / (2 * (k : ℝ) ^ 2) < t :=
        lt_of_not_ge fun hle => ht ⟨not_lt.mp h1, hle⟩
      apply deriv_bump1_eq_zero_of_gt
      rw [abs_of_pos (mul_pos hkpos htp)]
      have := mul_lt_mul_of_pos_left h2 hkpos
      field_simp at this; linarith
  · rfl

lemma tsupport_theta_subset {k : ℕ} (hk : 1 ≤ k) :
    tsupport (theta k) ⊆ Icc (1 / (4 * (k : ℝ) ^ 2)) (1 / (2 * (k : ℝ) ^ 2)) :=
  closure_minimal (fun t ht => by
    by_contra hnot; exact ht (theta_eq_zero_outside hk hnot)) isClosed_Icc

noncomputable def eta (x : Space 2) : ℝ := bump1 (x.ofLp 0) * bump1 (x.ofLp 1)

lemma box_subset_om0 {x : Space 2} (h0 : |x.ofLp 0| ≤ 1 / 2) (h1 : |x.ofLp 1| ≤ 1 / 2) :
    x ∈ om0 := by
  rw [om0, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 ≤ 1 / 2 := by
    simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt hsq)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

lemma box_time_subset_D0 {p : SpaceTime 2}
    (h0 : |p.1.ofLp 0| ≤ 1 / 2) (h1 : |p.1.ofLp 1| ≤ 1 / 2) (ht : p.2 ∈ Ioo (0 : ℝ) 1) :
    p ∈ D0 := by
  change phiD p < 0
  have hv0 : valley (p.1.ofLp 0) = 0 := valley_eq_zero_of_abs_le (by linarith)
  have hv1 : valley (p.1.ofLp 1) = 0 := valley_eq_zero_of_abs_le (by linarith)
  have hvt : valley (p.2 - 2) < c₀ :=
    valley_lt_c₀_iff.mpr (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  unfold phiD; linarith

/-- Smooth compactly supported product test function `F(x.0) * bump1(x.1) * G(t)`. -/
lemma prod_test_props {k : ℕ} (hk : 1 ≤ k) (F : ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFsupp : ∀ s : ℝ, 1 / 2 ≤ |s| → F s = 0) :
    let φ : SpaceTime 2 → ℝ := fun p => F (p.1.ofLp 0) * bump1 (p.1.ofLp 1) * theta k p.2
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D0 := by
  intro φ
  have hcd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((hF.comp ((coord 0).contDiff.comp contDiff_fst)).mul
      (contDiff_bump1.comp ((coord 1).contDiff.comp contDiff_fst))).mul
      ((contDiff_theta hk).comp contDiff_snd)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  let Kx : Set (Space 2) := Metric.closedBall 0 1
  let Kt : Set ℝ := Icc (1 / (4 * (k : ℝ) ^ 2)) (1 / (2 * (k : ℝ) ^ 2))
  have hKclosed : IsClosed {p : SpaceTime 2 |
      |p.1.ofLp 0| ≤ 1 / 2 ∧ |p.1.ofLp 1| ≤ 1 / 2 ∧ p.2 ∈ Kt} :=
    (isClosed_le (continuous_abs.comp ((coord 0).continuous.comp continuous_fst))
        continuous_const).inter
      ((isClosed_le (continuous_abs.comp ((coord 1).continuous.comp continuous_fst))
        continuous_const).inter
        (isClosed_Icc.preimage continuous_snd))
  have hsupp : Function.support φ ⊆
      {p : SpaceTime 2 | |p.1.ofLp 0| ≤ 1 / 2 ∧ |p.1.ofLp 1| ≤ 1 / 2 ∧ p.2 ∈ Kt} := by
    intro p hp
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; push Not at h; exact hp (by simp [φ, hFsupp _ h.le])
    · by_contra h; push Not at h; exact hp (by simp [φ, bump1_eq_zero h.le])
    · by_contra h; exact hp (by simp [φ, theta_eq_zero_outside hk h])
  have hts : tsupport φ ⊆
      {p : SpaceTime 2 | |p.1.ofLp 0| ≤ 1 / 2 ∧ |p.1.ofLp 1| ≤ 1 / 2 ∧ p.2 ∈ Kt} :=
    closure_minimal hsupp hKclosed
  have hKcomp : IsCompact (Kx ×ˢ Kt) := (isCompact_closedBall 0 1).prod isCompact_Icc
  have hsubK : tsupport φ ⊆ Kx ×ˢ Kt := fun p hp => by
    rcases hts hp with ⟨h0, h1, ht⟩
    exact ⟨Metric.ball_subset_closedBall (box_subset_om0 h0 h1), ht⟩
  have hsubD : tsupport φ ⊆ D0 := fun p hp => by
    rcases hts hp with ⟨h0, h1, ht1, ht2⟩
    refine box_time_subset_D0 h0 h1 ⟨lt_of_lt_of_le (by positivity) ht1, lt_of_le_of_lt ht2 ?_⟩
    have : 1 / (2 * (k : ℝ) ^ 2) ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hKcomp
    (subset_closure.trans hsubK), hsubD⟩

lemma partialX0_sep (F G H : ℝ → ℝ) (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (p : SpaceTime 2) :
    partialX 0 (fun q : SpaceTime 2 => F (q.1.ofLp 0) * G (q.1.ofLp 1) * H q.2) p =
      deriv F (p.1.ofLp 0) * G (p.1.ofLp 1) * H p.2 := by
  unfold partialX
  have hf : HasFDerivAt (fun x : Space 2 => F (x.ofLp 0))
      (deriv F (p.1.ofLp 0) • coord 0) p.1 :=
    (hF (p.1.ofLp 0)).hasDerivAt.comp_hasFDerivAt p.1 (coord 0).hasFDerivAt
  have hg : HasFDerivAt (fun x : Space 2 => G (x.ofLp 1))
      (deriv G (p.1.ofLp 1) • coord 1) p.1 :=
    (hG (p.1.ofLp 1)).hasDerivAt.comp_hasFDerivAt p.1 (coord 1).hasFDerivAt
  have hmul : HasFDerivAt (fun x : Space 2 => F (x.ofLp 0) * G (x.ofLp 1))
      (F (p.1.ofLp 0) • (deriv G (p.1.ofLp 1) • coord 1) +
        G (p.1.ofLp 1) • (deriv F (p.1.ofLp 0) • coord 0)) p.1 := hf.mul hg
  have hfg : HasFDerivAt (fun x : Space 2 => F (x.ofLp 0) * G (x.ofLp 1) * H p.2)
      (H p.2 • (F (p.1.ofLp 0) • (deriv G (p.1.ofLp 1) • coord 1) +
        G (p.1.ofLp 1) • (deriv F (p.1.ofLp 0) • coord 0))) p.1 := by
    simpa only [mul_comm _ (H p.2)] using hmul.const_mul (H p.2)
  rw [hfg.fderiv]
  simp [coord]; ring

lemma partialT_sep (F G H : ℝ → ℝ) (hH : Differentiable ℝ H) (p : SpaceTime 2) :
    partialT (fun q : SpaceTime 2 => F (q.1.ofLp 0) * G (q.1.ofLp 1) * H q.2) p =
      F (p.1.ofLp 0) * G (p.1.ofLp 1) * deriv H p.2 := by
  unfold partialT
  have hd : HasDerivAt (fun t : ℝ => (F (p.1.ofLp 0) * G (p.1.ofLp 1)) * H t)
      ((F (p.1.ofLp 0) * G (p.1.ofLp 1)) * deriv H p.2) p.2 :=
    (hH p.2).hasDerivAt.const_mul _
  exact hd.deriv

/-- Cauchy-Schwarz + small-support `L^2(D0)` bound for `w ∈ L^2(D0)` against a bounded
measurable function supported in `[-1/2, 1/2]^2 × [0, 1/(2 k^2)]`. -/
lemma abs_integral_mul_le_div_k {k : ℕ} (hk : 1 ≤ k) {w φ : SpaceTime 2 → ℝ}
    (hw : MemLp w 2 (volume.restrict D0)) (hφc : Continuous φ)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ p : SpaceTime 2, |φ p| ≤ M)
    (hsupp : ∀ p ∈ D0, φ p ≠ 0 →
      |p.1.ofLp 0| ≤ 1 / 2 ∧ |p.1.ofLp 1| ≤ 1 / 2 ∧ p.2 ≤ 1 / (2 * (k : ℝ) ^ 2)) :
    |∫ p in D0, w p * φ p| ≤ M / (k : ℝ) * Real.sqrt (∫ p in D0, (w p) ^ 2) := by
  let μ : Measure (SpaceTime 2) := volume.restrict D0
  let S : Set (SpaceTime 2) :=
    {x : Space 2 | x.ofLp 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        x.ofLp 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} ×ˢ
      Icc (0 : ℝ) (1 / (2 * (k : ℝ) ^ 2))
  have hSm : MeasurableSet S :=
    (((measurableSet_Icc.preimage (coord 0).measurable).inter
      (measurableSet_Icc.preimage (coord 1).measurable))).prod measurableSet_Icc
  have hvol_x : volume {x : Space 2 | x.ofLp 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      x.ofLp 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} = 1 := by
    have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    let B : Set (Space 2) := {x | x.ofLp 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        x.ofLp 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)}
    have hBm : MeasurableSet B :=
      (measurableSet_Icc.preimage (coord 0).measurable).inter
        (measurableSet_Icc.preimage (coord 1).measurable)
    have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' B =
        Set.univ.pi (fun _ : Fin 2 => Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext y; simp [B, Pi.le_def, Fin.forall_fin_two]; tauto
    change volume B = 1
    rw [← hmp.measure_preimage hBm.nullMeasurableSet, hpre, volume_pi, Measure.pi_pi,
      Fin.prod_univ_two, Real.volume_Icc]
    norm_num
  have hvol_S : volume S = ENNReal.ofReal (1 / (2 * (k : ℝ) ^ 2)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvol_x, one_mul, Real.volume_Icc, sub_zero]
  have hμS : μ S ≤ ENNReal.ofReal (1 / (2 * (k : ℝ) ^ 2)) :=
    (Measure.restrict_apply_le D0 S).trans (le_of_eq hvol_S)
  have hμS_fin : μ S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμS
  have hφ_ind : ∀ p ∈ D0, φ p = S.indicator φ p := fun p hp => by
    by_cases h0 : φ p = 0
    · by_cases hpS : p ∈ S
      · exact (Set.indicator_of_mem hpS φ).symm
      · rw [Set.indicator_of_notMem hpS, h0]
    · rcases hsupp p hp h0 with ⟨ha, hb, ht⟩
      have htp : 0 < p.2 := (D0_subset_Q hp).2.1
      have hpS : p ∈ S := ⟨⟨abs_le.mp ha, abs_le.mp hb⟩, ⟨htp.le, ht⟩⟩
      exact (Set.indicator_of_mem hpS φ).symm
  have hφ_mem : MemLp φ 2 μ := by
    have : IsFiniteMeasure (μ.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hμS_fin.lt_top⟩
    have hind : MemLp (S.indicator φ) 2 μ :=
      (memLp_indicator_iff_restrict hSm).mpr
        (MemLp.of_bound hφc.aestronglyMeasurable M
          (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hbd p))
    exact hind.ae_eq ((ae_restrict_iff' isOpen_D0.measurableSet).mpr
      (Eventually.of_forall fun p hp => (hφ_ind p hp).symm))
  have hcs : |∫ p, w p * φ p ∂μ| ≤
      Real.sqrt (∫ p, (w p) ^ 2 ∂μ) * Real.sqrt (∫ p, (φ p) ^ 2 ∂μ) := by
    have h1 : |∫ p, w p * φ p ∂μ| ≤ ∫ p, |w p| * |φ p| ∂μ :=
      (abs_integral_le_integral_abs).trans
        (le_of_eq (integral_congr_ae (Eventually.of_forall fun p => abs_mul (w p) (φ p))))
    have h22 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hwn : MemLp (fun p => |w p|) (ENNReal.ofReal 2) μ := by
      rw [h22]; simpa [Real.norm_eq_abs] using hw.norm
    have hφn : MemLp (fun p => |φ p|) (ENNReal.ofReal 2) μ := by
      rw [h22]; simpa [Real.norm_eq_abs] using hφ_mem.norm
    have h2 := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hwn hφn
    have hnw : (∫ p, ‖|w p|‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ p, (w p) ^ 2 ∂μ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun p => by simp [sq_abs])
    have hnφ : (∫ p, ‖|φ p|‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ p, (φ p) ^ 2 ∂μ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun p => by simp [sq_abs])
    have hlhs : ∫ p, ‖|w p|‖ * ‖|φ p|‖ ∂μ = ∫ p, |w p| * |φ p| ∂μ :=
      integral_congr_ae (Eventually.of_forall fun p => by simp)
    rw [hlhs, hnw, hnφ] at h2
    exact h1.trans h2
  have hφ_sq : ∫ p, (φ p) ^ 2 ∂μ ≤ (M / (k : ℝ)) ^ 2 := by
    have heq : ∫ p, (φ p) ^ 2 ∂μ = ∫ p, S.indicator (fun _ => (φ p) ^ 2) p ∂μ := by
      refine setIntegral_congr_fun isOpen_D0.measurableSet fun p hp => ?_
      by_cases hS : p ∈ S
      · simp [hS]
      · have h0 : φ p = 0 := by
          by_contra hne
          rcases hsupp p hp hne with ⟨ha, hb, ht⟩
          exact hS ⟨⟨abs_le.mp ha, abs_le.mp hb⟩, (D0_subset_Q hp).2.1.le, ht⟩
        simp [hS, h0]
    have hle1 : ∫ p, (φ p) ^ 2 ∂μ ≤ ∫ p, S.indicator (fun _ => M ^ 2) p ∂μ := by
      refine integral_mono_ae hφ_mem.integrable_sq (integrable_indicator_iff hSm |>.mpr
        (integrableOn_const hμS_fin)) ?_
      refine (ae_restrict_iff' isOpen_D0.measurableSet).mpr (Eventually.of_forall fun p hp => ?_)
      by_cases hS : p ∈ S
      · simp only [Set.indicator_of_mem hS]
        have := hbd p; nlinarith [abs_nonneg (φ p), sq_abs (φ p)]
      · have h0 : φ p = 0 := by
          by_contra hne
          rcases hsupp p hp hne with ⟨ha, hb, ht⟩
          exact hS ⟨⟨abs_le.mp ha, abs_le.mp hb⟩, (D0_subset_Q hp).2.1.le, ht⟩
        simp [hS, h0]
    rw [integral_indicator_const _ hSm, smul_eq_mul] at hle1
    have hreal : μ.real S ≤ 1 / (2 * (k : ℝ) ^ 2) := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμS).trans
        (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
    have hstep : μ.real S * M ^ 2 ≤ 1 / (2 * (k : ℝ) ^ 2) * M ^ 2 :=
      mul_le_mul_of_nonneg_right hreal (sq_nonneg M)
    have hstep2 : 1 / (2 * (k : ℝ) ^ 2) * M ^ 2 ≤ (M / (k : ℝ)) ^ 2 := by
      rw [div_pow]; field_simp; nlinarith [sq_nonneg M]
    exact hle1.trans (hstep.trans hstep2)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
  have hsqrt : Real.sqrt (∫ p, (φ p) ^ 2 ∂μ) ≤ M / (k : ℝ) :=
    (Real.sqrt_le_sqrt hφ_sq).trans (by rw [Real.sqrt_sq (div_nonneg hM hkpos.le)])
  calc |∫ p, w p * φ p ∂μ|
      ≤ Real.sqrt (∫ p, (w p) ^ 2 ∂μ) * Real.sqrt (∫ p, (φ p) ^ 2 ∂μ) := hcs
    _ ≤ Real.sqrt (∫ p, (w p) ^ 2 ∂μ) * (M / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = M / (k : ℝ) * Real.sqrt (∫ p, (w p) ^ 2 ∂μ) := mul_comm _ _

lemma h21_components_le {u : SpaceTime 2 → ℝ} (hu : H21Data D0 u) :
    Real.sqrt (∫ p in D0, (u p) ^ 2) ≤ h21Norm hu ∧
    Real.sqrt (∫ p in D0, (hu.dx 0 p) ^ 2) ≤ h21Norm hu ∧
    Real.sqrt (∫ p in D0, (hu.dxx 0 0 p) ^ 2) ≤ h21Norm hu ∧
    Real.sqrt (∫ p in D0, (hu.dt p) ^ 2) ≤ h21Norm hu := by
  have hnn_u : 0 ≤ ∫ p in D0, (u p) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn_dx : ∀ i : Fin 2, 0 ≤ ∫ p in D0, (hu.dx i p) ^ 2 :=
    fun _ => integral_nonneg fun _ => sq_nonneg _
  have hnn_dxx : ∀ i j : Fin 2, 0 ≤ ∫ p in D0, (hu.dxx i j p) ^ 2 :=
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hnn_dt : 0 ≤ ∫ p in D0, (hu.dt p) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold h21Norm
  simp only [Fin.sum_univ_two]
  have hd0 := hnn_dx 0; have hd1 := hnn_dx 1
  have h00 := hnn_dxx 0 0; have h01 := hnn_dxx 0 1
  have h10 := hnn_dxx 1 0; have h11 := hnn_dxx 1 1
  exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith),
    Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith)⟩

lemma compact_bound_1d (f : ℝ → ℝ) (hf : Continuous f) (hsupp : ∀ s : ℝ, 1 / 2 ≤ |s| → f s = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |f s| ≤ M := by
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (-(1 / 2 : ℝ)) (1 / 2))) with ⟨B, hB⟩
  refine ⟨max B 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : |s| < 1 / 2
  · have hbs : |f s| ≤ B := by simpa [Real.norm_eq_abs] using hB s (abs_le.mp hs.le)
    exact hbs.trans (le_max_left _ _)
  · push Not at hs; simp [hsupp s hs]

lemma sin_sq_bump_lower {k : ℕ} (hk : 4 ≤ k) :
    (1 : ℝ) / 16 ≤ ∫ x in om0, bump1 (x.ofLp 0) * bump1 (x.ofLp 1) * (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2 := by
  let Q : Set (Space 2) :=
    {x | x.ofLp 0 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) ∧ x.ofLp 1 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)}
  have hQsub : Q ⊆ om0 := fun x ⟨h0, h1⟩ =>
    box_subset_om0 (by linarith [abs_le.mpr h0]) (by linarith [abs_le.mpr h1])
  have hcont : Continuous (fun x : Space 2 =>
      bump1 (x.ofLp 0) * bump1 (x.ofLp 1) * (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2) :=
    ((contDiff_bump1.continuous.comp (coord 0).continuous).mul
      (contDiff_bump1.continuous.comp (coord 1).continuous)).mul
      ((Real.continuous_sin.comp (continuous_const.mul (coord 0).continuous)).pow 2)
  have hint_om : IntegrableOn (fun x : Space 2 =>
      bump1 (x.ofLp 0) * bump1 (x.ofLp 1) * (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2) om0 volume := by
    have hfin : volume om0 ≠ ⊤ :=
      ne_of_lt (ProperSpace.isCompact_closedBall (0 : Space 2) 1 |>.measure_lt_top |>
        lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall))
    have : IsFiniteMeasure (volume.restrict om0) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    exact Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (bump1_nonneg _) (bump1_nonneg _))
        (sq_nonneg _))]
      have h1 := bump1_le_one (x.ofLp 0)
      have h2 := bump1_le_one (x.ofLp 1)
      have h3 : (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      exact mul_le_one₀ (mul_le_one₀ h1 (bump1_nonneg _) h2) (sq_nonneg _) h3)
  have hmono : ∫ x in Q,
      bump1 (x.ofLp 0) * bump1 (x.ofLp 1) * (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2 ≤
      ∫ x in om0,
      bump1 (x.ofLp 0) * bump1 (x.ofLp 1) * (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2 :=
    setIntegral_mono_set hint_om
      (Eventually.of_forall fun _ =>
        mul_nonneg (mul_nonneg (bump1_nonneg _) (bump1_nonneg _)) (sq_nonneg _))
      (Eventually.of_forall hQsub)
  have honQ : ∫ x in Q,
      bump1 (x.ofLp 0) * bump1 (x.ofLp 1) * (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2 =
      ∫ x in Q, (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2 :=
    setIntegral_congr_fun
      ((measurableSet_Icc.preimage (coord 0).measurable).inter
        (measurableSet_Icc.preimage (coord 1).measurable))
      fun x ⟨h0, h1⟩ => by
        rw [bump1_eq_one (abs_le.mpr h0), bump1_eq_one (abs_le.mpr h1), one_mul, one_mul]
  have hprod : ∫ x in Q, (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2 =
      (1 / 2 : ℝ) * ∫ s in (-(1 / 4 : ℝ))..(1 / 4), (Real.sin ((k : ℝ) * s)) ^ 2 := by
    let e2 : (ℝ × ℝ) ≃ᵐ Space 2 :=
      (MeasurableEquiv.finTwoArrow.symm).trans (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e2 (volume.prod volume) volume :=
      (volume_preserving_finTwoArrow ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 2))
    have hpre : e2 ⁻¹' Q = Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 4 : ℝ)) (1 / 4) := by
      ext ⟨a, b⟩; simp [e2, Q]; tauto
    rw [← hmp.setIntegral_preimage_emb e2.measurableEmbedding _ Q, hpre]
    have hfn : (fun z : ℝ × ℝ => (Real.sin ((k : ℝ) * (e2 z).ofLp 0)) ^ 2) =
        fun z : ℝ × ℝ => (Real.sin ((k : ℝ) * z.1)) ^ 2 * (1 : ℝ) := by
      funext ⟨a, b⟩; simp [e2]
    rw [hfn, ← Measure.prod_restrict,
      integral_prod_mul (f := fun s : ℝ => (Real.sin ((k : ℝ) * s)) ^ 2) (g := fun _ : ℝ => (1 : ℝ))]
    have hI2 : ∫ _ : ℝ in Icc (-(1 / 4 : ℝ)) (1 / 4), (1 : ℝ) = 1 / 2 := by
      simp; norm_num
    have hI1 : ∫ s in Icc (-(1 / 4 : ℝ)) (1 / 4), (Real.sin ((k : ℝ) * s)) ^ 2 =
        ∫ s in (-(1 / 4 : ℝ))..(1 / 4), (Real.sin ((k : ℝ) * s)) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [hI2, hI1, mul_comm]
  have h1d : (1 : ℝ) / 8 ≤ ∫ s in (-(1 / 4 : ℝ))..(1 / 4), (Real.sin ((k : ℝ) * s)) ^ 2 := by
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < k := by linarith
    have htrig : ∀ s : ℝ, (Real.sin ((k : ℝ) * s)) ^ 2 =
        (1 : ℝ) / 2 - (1 / 2) * Real.cos ((2 * (k : ℝ)) * s) := fun s => by
      have := Real.cos_two_mul ((k : ℝ) * s)
      have hss := Real.sin_sq_add_cos_sq ((k : ℝ) * s)
      have heq : 2 * ((k : ℝ) * s) = (2 * (k : ℝ)) * s := by ring
      rw [heq] at this; linarith
    simp_rw [htrig]
    have hsub := intervalIntegral.integral_sub (a := -(1 / 4 : ℝ)) (b := (1 / 4 : ℝ))
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ) / 2))
      (IntervalIntegrable.const_mul (f := fun s : ℝ => Real.cos (2 * (k : ℝ) * s))
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
          (-(1 / 4 : ℝ)) (1 / 4 : ℝ)) ((1 : ℝ) / 2))
    rw [hsub, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) (by positivity : (2 * (k : ℝ)) ≠ 0),
      integral_cos]
    simp only [smul_eq_mul, mul_neg, Real.sin_neg]
    have hsbd : Real.sin (2 * (k : ℝ) * (1 / 4)) ≤ 1 := Real.sin_le_one _
    have hdiv : (2 * (k : ℝ))⁻¹ * (Real.sin (2 * (k : ℝ) * (1 / 4)) -
        -Real.sin (2 * (k : ℝ) * (1 / 4))) ≤ 1 / 4 := by
      have : (2 * (k : ℝ))⁻¹ * (2 * Real.sin (2 * (k : ℝ) * (1 / 4))) =
          Real.sin (2 * (k : ℝ) * (1 / 4)) / (k : ℝ) := by field_simp
      calc (2 * (k : ℝ))⁻¹ * (Real.sin (2 * (k : ℝ) * (1 / 4)) -
              -Real.sin (2 * (k : ℝ) * (1 / 4)))
          = Real.sin (2 * (k : ℝ) * (1 / 4)) / (k : ℝ) := by
              rw [← this]; ring
        _ ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_right hsbd hkpos.le
        _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk4
    nlinarith
  linarith [mul_le_mul_of_nonneg_left h1d (by norm_num : (0 : ℝ) ≤ 1 / 2)]

lemma l2Norm_sin_le (k : ℕ) :
    l2Norm om0 (fun x : Space 2 => Real.sin ((k : ℝ) * x.ofLp 0)) ≤ 2 := by
  have hsub : om0 ⊆ {x : Space 2 | x.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1} :=
    fun x hx => ⟨abs_le.mp (om0_coords hx).1.le, abs_le.mp (om0_coords hx).2.le⟩
  have hvol_box : volume {x : Space 2 | x.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1} =
      ENNReal.ofReal 4 := by
    have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    let B : Set (Space 2) := {x | x.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1}
    have hBm : MeasurableSet B :=
      (measurableSet_Icc.preimage (coord 0).measurable).inter
        (measurableSet_Icc.preimage (coord 1).measurable)
    have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' B =
        Set.univ.pi (fun _ : Fin 2 => Icc (-1 : ℝ) 1) := by
      ext y; simp [B, Pi.le_def, Fin.forall_fin_two]; tauto
    change volume B = ENNReal.ofReal 4
    rw [← hmp.measure_preimage hBm.nullMeasurableSet, hpre, volume_pi, Measure.pi_pi,
      Fin.prod_univ_two, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hvol_om : volume om0 ≤ ENNReal.ofReal 4 := (measure_mono hsub).trans (le_of_eq hvol_box)
  have hfin : volume om0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_om
  have hint : IntegrableOn (fun x : Space 2 => (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2) om0 volume :=
    (integrableOn_const hfin (C := (1 : ℝ))).mono'
      (((Real.continuous_sin.comp (continuous_const.mul (coord 0).continuous)).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _)
  have hle : ∫ x in om0, (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2 ≤ 4 := by
    calc ∫ x in om0, (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2
        ≤ ∫ _ in om0, (1 : ℝ) :=
            setIntegral_mono hint (integrableOn_const hfin) fun _ => Real.sin_sq_le_one _
      _ = volume.real om0 := by simp
      _ ≤ 4 := by
          rw [Measure.real]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_om).trans
            (by norm_num)
  unfold l2Norm
  exact (Real.sqrt_le_sqrt hle).trans (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

lemma memLp_sin_om0 (k : ℕ) :
    MemLp (fun x : Space 2 => Real.sin ((k : ℝ) * x.ofLp 0)) 2 (volume.restrict om0) := by
  have hfin : volume om0 < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (ProperSpace.isCompact_closedBall (0 : Space 2) 1).measure_lt_top
  have : IsFiniteMeasure (volume.restrict om0) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact MemLp.of_bound
    ((Real.continuous_sin.comp (continuous_const.mul (coord 0).continuous)).aestronglyMeasurable) 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

lemma contDiff_top_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.mpr fun m =>
    (hf.of_le (WithTop.coe_le_coe.mpr le_top : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).iterate_deriv' m 1

theorem main_disproof : ¬ (∀ (n : ℕ), 1 ≤ n →
    ∀ (T : ℝ), 0 < T →
    ∀ (Ω : Set (Space n)), IsSmoothDomain Ω → Bornology.IsBounded Ω →
    ∀ (ν : Space n → Space n), IsOuterUnitNormal Ω ν →
    ∀ (D : Set (SpaceTime n)), IsSmoothDomain D → D ⊆ Ω ×ˢ Ioo 0 T →
    ∀ (ω : Set (Space n)), IsOpen ω → ω.Nonempty → IsConnected ω → ω ⊆ Ω →
    ∀ (Γ : Set (Space n)), IsSubboundary Ω Γ →
    ∀ (ε : ℝ), 0 < ε → ε < T - ε →
    ω ×ˢ ({0} : Set ℝ) ⊆ frontier D →
    Γ ×ˢ Ioo ε (T - ε) ⊆ frontier D →
    ∃ C : ℝ, 0 < C ∧
      ∀ (g₀ : SpaceTime n → ℝ) (hg₀ : H321Data Ω ν Γ (Ioo ε (T - ε)) g₀)
        (g₁ : SpaceTime n → ℝ) (hg₁ : H121Data Ω Γ (Ioo ε (T - ε)) g₁)
        (u₀ : Space n → ℝ), MemLp u₀ 2 (volume.restrict ω) →
      ∃ (u : SpaceTime n → ℝ) (hu : H21Data D u),
        HasInitialTrace D ω u hu u₀ ∧
        HasLateralTrace D ν Γ (Ioo ε (T - ε)) u hu g₀ ∧
        HasNormalTrace D Γ (Ioo ε (T - ε)) u hu g₁ ∧
        h21Norm hu ≤
          C * h321Norm hg₀ + C * h121Norm hg₁ + C * l2Norm ω u₀) := by
  intro hmain
  rcases om0_props with ⟨hom_open, hom_ne, hom_conn, hom_sub, hom_bd⟩
  rcases Gamma0_props with ⟨hGam_sub, hGam_bd⟩
  rcases hmain 2 (by norm_num) 4 (by norm_num) Om0 isSmoothDomain_Om0 isBounded_Om0
    nu0 isOuterUnitNormal_nu0 D0 isSmoothDomain_D0 D0_subset_Q
    om0 hom_open hom_ne hom_conn hom_sub Gamma0 hGam_sub 1 (by norm_num) (by norm_num)
    hom_bd hGam_bd with ⟨C, hCpos, hext⟩
  let db : ℝ → ℝ := deriv bump1
  let ddb : ℝ → ℝ := deriv (deriv bump1)
  have hcd_db : ContDiff ℝ (⊤ : ℕ∞) db :=
    contDiff_infty.mpr fun m => (contDiff_bump1.of_le (show ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) from
      WithTop.coe_le_coe.mpr le_top)).iterate_deriv' m 1
  have hcd_ddb : ContDiff ℝ (⊤ : ℕ∞) ddb :=
    contDiff_infty.mpr fun m => (hcd_db.of_le (show ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) from
      WithTop.coe_le_coe.mpr le_top)).iterate_deriv' m 1
  have hdb_supp : ∀ s : ℝ, 1 / 2 ≤ |s| → db s = 0 := fun s hs => by
    rcases eq_or_lt_of_le hs with heq | hlt
    · have ht : Tendsto db (𝓝[>] s) (𝓝 (db s)) :=
        hcd_db.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      by_cases hsp : 0 ≤ s
      · have hs12 : s = 1 / 2 := by rw [abs_of_nonneg hsp] at heq; exact heq.symm
        subst hs12
        refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with u (hu : 1 / 2 < u)
          using (deriv_bump1_eq_zero_of_gt (lt_of_lt_of_le hu (le_abs_self u))).symm
      · have hs12 : s = -(1 / 2) := by push Not at hsp; rw [abs_of_neg hsp] at heq; linarith
        subst hs12
        have ht' : Tendsto db (𝓝[<] (-(1 / 2 : ℝ))) (𝓝 (db (-(1 / 2)))) :=
          hcd_db.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine tendsto_nhds_unique ht' (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with u (hu : u < -(1 / 2))
          using (deriv_bump1_eq_zero_of_gt (by rw [abs_of_neg (by linarith)]; linarith)).symm
    · exact deriv_bump1_eq_zero_of_gt hlt
  have hddb_supp : ∀ s : ℝ, 1 / 2 ≤ |s| → ddb s = 0 := fun s hs => by
    have hgt : ∀ u : ℝ, 1 / 2 < |u| → ddb u = 0 := fun u hu => by
      have heq : db =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
          using hdb_supp v hv.le
      rw [show ddb u = deriv db u from rfl, heq.deriv_eq, deriv_const]
    rcases eq_or_lt_of_le hs with heq | hlt
    · by_cases hsp : 0 ≤ s
      · have hs12 : s = 1 / 2 := by rw [abs_of_nonneg hsp] at heq; exact heq.symm
        subst hs12
        refine tendsto_nhds_unique
          (hcd_ddb.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 / 2 : ℝ))))
          (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with u (hu : 1 / 2 < u)
          using (hgt u (lt_of_lt_of_le hu (le_abs_self u))).symm
      · have hs12 : s = -(1 / 2) := by push Not at hsp; rw [abs_of_neg hsp] at heq; linarith
        subst hs12
        refine tendsto_nhds_unique
          (hcd_ddb.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (-(1 / 2 : ℝ)))))
          (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with u (hu : u < -(1 / 2))
          using (hgt u (by rw [abs_of_neg (by linarith)]; linarith)).symm
    · exact hgt s hlt
  rcases compact_bound_1d db hcd_db.continuous hdb_supp with ⟨M₁, hM₁, hbd₁⟩
  rcases compact_bound_1d ddb hcd_ddb.continuous hddb_supp with ⟨M₂, hM₂, hbd₂⟩
  let K : ℝ := 1 + M₁ + 2 * M₁ * M₁ + M₂ * M₁
  have hKpos : 0 < K := by positivity
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max 4 (32 * K * C))
  have hk4 : 4 ≤ k := by
    have : (4 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk_gt
    exact_mod_cast this.le
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk1)
  let u₀ : Space 2 → ℝ := fun x => Real.sin ((k : ℝ) * x.ofLp 0)
  rcases hext 0 zeroH321 0 zeroH121 u₀ (memLp_sin_om0 k) with
    ⟨u, hu, hinit, _, _, hnorm⟩
  rw [h321Norm_zero, h121Norm_zero, mul_zero, zero_add, zero_add] at hnorm
  have hnorm_le : h21Norm hu ≤ 2 * C :=
    hnorm.trans (by linarith [mul_le_mul_of_nonneg_left (l2Norm_sin_le k) hCpos.le])
  let F₁ : ℝ → ℝ := fun s => bump1 s * Real.sin ((k : ℝ) * s)
  let F₂ : ℝ → ℝ := fun s => db s * Real.sin ((k : ℝ) * s)
  let F₃ : ℝ → ℝ := fun s => ddb s * Real.sin ((k : ℝ) * s)
  let ψ : SpaceTime 2 → ℝ := fun p =>
    F₁ (p.1.ofLp 0) * bump1 (p.1.ofLp 1) * bump1 ((k : ℝ) ^ 2 * p.2)
  have hF₁_cd : ContDiff ℝ (⊤ : ℕ∞) F₁ :=
    contDiff_bump1.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hF₂_cd : ContDiff ℝ (⊤ : ℕ∞) F₂ :=
    hcd_db.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hF₃_cd : ContDiff ℝ (⊤ : ℕ∞) F₃ :=
    hcd_ddb.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    ((hF₁_cd.comp ((coord 0).contDiff.comp contDiff_fst)).mul
      (contDiff_bump1.comp ((coord 1).contDiff.comp contDiff_fst))).mul
      (contDiff_bump1.comp (contDiff_const.mul contDiff_snd))
  have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hψ_ts : tsupport ψ ⊆
      {p : SpaceTime 2 | |p.1.ofLp 0| ≤ 1 / 2 ∧ |p.1.ofLp 1| ≤ 1 / 2 ∧
        |p.2| ≤ 1 / (2 * (k : ℝ) ^ 2)} := by
    refine closure_minimal (fun p hp => ⟨?_, ?_, ?_⟩)
      ((isClosed_le (continuous_abs.comp ((coord 0).continuous.comp continuous_fst))
          continuous_const).inter
        ((isClosed_le (continuous_abs.comp ((coord 1).continuous.comp continuous_fst))
          continuous_const).inter
          (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)))
    · by_contra h; push Not at h; exact hp (by simp [ψ, F₁, bump1_eq_zero h.le])
    · by_contra h; push Not at h; exact hp (by simp [ψ, bump1_eq_zero h.le])
    · by_contra h; push Not at h
      have : 1 / 2 ≤ |(k : ℝ) ^ 2 * p.2| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
        have := mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)
        field_simp at this; linarith
      exact hp (by simp [ψ, bump1_eq_zero this])
  have hψ_cs : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space 2) 1).prod
        (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)))
      (subset_closure.trans fun p hp => ?_)
    rcases hψ_ts hp with ⟨h0, h1, ht⟩
    have hle : 1 / (2 * (k : ℝ) ^ 2) ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨Metric.ball_subset_closedBall (box_subset_om0 h0 h1), abs_le.mp (ht.trans hle)⟩
  have hψ_bd : tsupport ψ ∩ frontier D0 ⊆ om0 ×ˢ ({0} : Set ℝ) := by
    rintro p ⟨hp1, hp2⟩
    rcases hψ_ts hp1 with ⟨h0, h1, ht⟩
    rw [frontier_D0] at hp2
    have hp2' : phiD p = 0 := hp2
    have hv0 : valley (p.1.ofLp 0) = 0 := valley_eq_zero_of_abs_le (by linarith)
    have hv1 : valley (p.1.ofLp 1) = 0 := valley_eq_zero_of_abs_le (by linarith)
    have hvt : valley (p.2 - 2) = c₀ := by unfold phiD at hp2'; linarith
    have habs : |p.2 - 2| = 2 := valley_eq_c₀_iff.mp hvt
    have ht12 : |p.2| ≤ 1 / 2 :=
      ht.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    rw [abs_le] at ht12
    rw [abs_of_neg (by linarith)] at habs
    exact ⟨box_subset_om0 h0 h1, by change p.2 = 0; linarith⟩
  have htrace := hinit ψ hψ_cd hψ_cs hψ_bd
  have hrhs : (1 : ℝ) / 16 ≤ |∫ p in D0, (u p * partialT ψ p + hu.dt p * ψ p)| := by
    rw [htrace, abs_neg]
    have heq : (∫ x in om0, u₀ x * ψ (x, 0)) =
        ∫ x in om0, bump1 (x.ofLp 0) * bump1 (x.ofLp 1) * (Real.sin ((k : ℝ) * x.ofLp 0)) ^ 2 := by
      refine setIntegral_congr_fun hom_open.measurableSet fun x _ => ?_
      simp only [u₀, ψ, F₁, mul_zero, bump1_eq_one (by norm_num : |(0 : ℝ)| ≤ 1 / 4)]
      ring
    rw [heq]
    exact (sin_sq_bump_lower hk4).trans (le_abs_self _)
  let φ₁ : SpaceTime 2 → ℝ := fun p => F₁ (p.1.ofLp 0) * bump1 (p.1.ofLp 1) * theta k p.2
  let φ₂ : SpaceTime 2 → ℝ := fun p => F₂ (p.1.ofLp 0) * bump1 (p.1.ofLp 1) * theta k p.2
  let φ₃ : SpaceTime 2 → ℝ := fun p => F₃ (p.1.ofLp 0) * bump1 (p.1.ofLp 1) * theta k p.2
  rcases prod_test_props hk1 F₁ hF₁_cd (fun s hs => by simp [F₁, bump1_eq_zero hs]) with
    ⟨hφ₁_cd, hφ₁_cs, hφ₁_sub⟩
  rcases prod_test_props hk1 F₂ hF₂_cd (fun s hs => by simp [F₂, hdb_supp s hs]) with
    ⟨hφ₂_cd, hφ₂_cs, hφ₂_sub⟩
  rcases prod_test_props hk1 F₃ hF₃_cd (fun s hs => by simp [F₃, hddb_supp s hs]) with
    ⟨hφ₃_cd, hφ₃_cs, hφ₃_sub⟩
  have hdF₁ : ∀ s : ℝ, deriv F₁ s =
      db s * Real.sin ((k : ℝ) * s) + bump1 s * ((k : ℝ) * Real.cos ((k : ℝ) * s)) := fun s => by
    have h1 : HasDerivAt bump1 (db s) s := (contDiff_bump1.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun u => Real.sin ((k : ℝ) * u)) ((k : ℝ) * Real.cos ((k : ℝ) * s)) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin ((k : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (k : ℝ))
    exact (h1.mul h2).deriv
  have hddF₁ : ∀ s : ℝ, deriv (deriv F₁) s =
      ddb s * Real.sin ((k : ℝ) * s) + 2 * db s * ((k : ℝ) * Real.cos ((k : ℝ) * s)) -
        (k : ℝ) ^ 2 * bump1 s * Real.sin ((k : ℝ) * s) := fun s => by
    have heq : deriv F₁ = fun u =>
        db u * Real.sin ((k : ℝ) * u) + bump1 u * ((k : ℝ) * Real.cos ((k : ℝ) * u)) :=
      funext hdF₁
    rw [heq]
    have hdb' : HasDerivAt db (ddb s) s := (hcd_db.differentiable (by simp) s).hasDerivAt
    have hb' : HasDerivAt bump1 (db s) s := (contDiff_bump1.differentiable (by simp) s).hasDerivAt
    have hsin' : HasDerivAt (fun u => Real.sin ((k : ℝ) * u))
        ((k : ℝ) * Real.cos ((k : ℝ) * s)) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin ((k : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (k : ℝ))
    have hcos' : HasDerivAt (fun u => (k : ℝ) * Real.cos ((k : ℝ) * u))
        (-((k : ℝ) ^ 2 * Real.sin ((k : ℝ) * s))) s := by
      have hc : HasDerivAt (fun u => Real.cos ((k : ℝ) * u))
          (-((k : ℝ) * Real.sin ((k : ℝ) * s))) s := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_cos ((k : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (k : ℝ))
      have hcm := hc.const_mul (k : ℝ)
      rwa [show (k : ℝ) * -((k : ℝ) * Real.sin ((k : ℝ) * s)) =
        -((k : ℝ) ^ 2 * Real.sin ((k : ℝ) * s)) by ring] at hcm
    exact ((hdb'.mul hsin').add (hb'.mul hcos')).deriv.trans (by ring)
  have hdF₂ : ∀ s : ℝ, deriv F₂ s =
      ddb s * Real.sin ((k : ℝ) * s) + db s * ((k : ℝ) * Real.cos ((k : ℝ) * s)) := fun s => by
    have h1 : HasDerivAt db (ddb s) s := (hcd_db.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun u => Real.sin ((k : ℝ) * u))
        ((k : ℝ) * Real.cos ((k : ℝ) * s)) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin ((k : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (k : ℝ))
    exact (h1.mul h2).deriv
  have hpT_decomp : ∀ p ∈ D0,
      partialT ψ p = -partialX 0 (partialX 0 φ₁) p + 2 * partialX 0 φ₂ p - φ₃ p := by
    intro p hp
    have htp : 0 < p.2 := (D0_subset_Q hp).2.1
    have hH : Differentiable ℝ (fun t : ℝ => bump1 ((k : ℝ) ^ 2 * t)) :=
      (contDiff_bump1.comp (contDiff_const.mul contDiff_id)).differentiable (by simp)
    have hdH : deriv (fun t : ℝ => bump1 ((k : ℝ) ^ 2 * t)) p.2 = (k : ℝ) ^ 2 * theta k p.2 := by
      have h1 : HasDerivAt (fun t : ℝ => bump1 ((k : ℝ) ^ 2 * t))
          (db ((k : ℝ) ^ 2 * p.2) * (k : ℝ) ^ 2) p.2 := by
        simpa [Function.comp_def] using (contDiff_bump1.differentiable (by simp) ((k : ℝ) ^ 2 * p.2)).hasDerivAt.comp p.2
          ((hasDerivAt_id p.2).const_mul ((k : ℝ) ^ 2))
      rw [h1.deriv, theta, if_pos htp]; ring
    have hpt : partialT ψ p =
        (k : ℝ) ^ 2 * F₁ (p.1.ofLp 0) * bump1 (p.1.ofLp 1) * theta k p.2 := by
      rw [partialT_sep F₁ bump1 (fun t => bump1 ((k : ℝ) ^ 2 * t)) hH p, hdH]; ring
    have hpx1_fn : partialX 0 φ₁ =
        fun q : SpaceTime 2 => deriv F₁ (q.1.ofLp 0) * bump1 (q.1.ofLp 1) * theta k q.2 :=
      funext fun q => partialX0_sep F₁ bump1 (theta k)
        (hF₁_cd.differentiable (by simp)) (contDiff_bump1.differentiable (by simp)) q
    have hpxx1 : partialX 0 (partialX 0 φ₁) p =
        deriv (deriv F₁) (p.1.ofLp 0) * bump1 (p.1.ofLp 1) * theta k p.2 := by
      rw [hpx1_fn]
      exact partialX0_sep (deriv F₁) bump1 (theta k)
        ((contDiff_top_deriv hF₁_cd).differentiable (by simp)) (contDiff_bump1.differentiable (by simp)) p
    have hpx2 : partialX 0 φ₂ p =
        deriv F₂ (p.1.ofLp 0) * bump1 (p.1.ofLp 1) * theta k p.2 :=
      partialX0_sep F₂ bump1 (theta k)
        (hF₂_cd.differentiable (by simp)) (contDiff_bump1.differentiable (by simp)) p
    rw [hpt, hpxx1, hpx2, hddF₁, hdF₂]
    simp only [φ₃, F₁, F₃]; ring
  have hint_prod : ∀ {w g : SpaceTime 2 → ℝ}, MemLp w 2 (volume.restrict D0) →
      Continuous g → HasCompactSupport g → IntegrableOn (fun p => w p * g p) D0 volume := by
    intro w g hw hgc hgcs
    rcases hgcs.exists_bound_of_continuous hgc with ⟨B, hB⟩
    let S := tsupport g
    have hSm : MeasurableSet S := isClosed_tsupport g |>.measurableSet
    have hSfin : (volume.restrict D0) S < ⊤ :=
      lt_of_le_of_lt (Measure.restrict_apply_le D0 S) hgcs.measure_lt_top
    have : IsFiniteMeasure ((volume.restrict D0).restrict S) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hg_lp : MemLp g 2 (volume.restrict D0) := by
      have hind : MemLp (S.indicator g) 2 (volume.restrict D0) :=
        (memLp_indicator_iff_restrict hSm).mpr
          (MemLp.of_bound hgc.aestronglyMeasurable B (Eventually.of_forall hB))
      exact hind.ae_eq (Eventually.of_forall fun p => by
        by_cases hp : p ∈ S
        · simp [hp]
        · have : g p = 0 := image_eq_zero_of_notMem_tsupport hp
          simp [hp, this])
    exact hw.integrable_mul hg_lp
  have hpx1_eq : partialX 0 φ₁ =
      fun q : SpaceTime 2 => deriv F₁ (q.1.ofLp 0) * bump1 (q.1.ofLp 1) * theta k q.2 :=
    funext fun q => partialX0_sep F₁ bump1 (theta k)
      (hF₁_cd.differentiable (by simp)) (contDiff_bump1.differentiable (by simp)) q
  have hpxx1_eq : partialX 0 (partialX 0 φ₁) =
      fun q : SpaceTime 2 => deriv (deriv F₁) (q.1.ofLp 0) * bump1 (q.1.ofLp 1) * theta k q.2 := by
    rw [hpx1_eq]
    exact funext fun q => partialX0_sep (deriv F₁) bump1 (theta k)
      ((contDiff_top_deriv hF₁_cd).differentiable (by simp)) (contDiff_bump1.differentiable (by simp)) q
  have hpx2_eq : partialX 0 φ₂ =
      fun q : SpaceTime 2 => deriv F₂ (q.1.ofLp 0) * bump1 (q.1.ofLp 1) * theta k q.2 :=
    funext fun q => partialX0_sep F₂ bump1 (theta k)
      (hF₂_cd.differentiable (by simp)) (contDiff_bump1.differentiable (by simp)) q
  have hpxx1_cs : Continuous (partialX 0 (partialX 0 φ₁)) ∧
      HasCompactSupport (partialX 0 (partialX 0 φ₁)) := by
    rw [hpxx1_eq]
    rcases prod_test_props hk1 (deriv (deriv F₁)) (contDiff_top_deriv (contDiff_top_deriv hF₁_cd))
      (fun s hs => by rw [hddF₁]; simp [hddb_supp s hs, hdb_supp s hs, bump1_eq_zero hs]) with
      ⟨hc, hcs, _⟩
    exact ⟨hc.continuous, hcs⟩
  have hpx2_cs : Continuous (partialX 0 φ₂) ∧ HasCompactSupport (partialX 0 φ₂) := by
    rw [hpx2_eq]
    rcases prod_test_props hk1 (deriv F₂) (contDiff_top_deriv hF₂_cd)
      (fun s hs => by rw [hdF₂]; simp [hddb_supp s hs, hdb_supp s hs]) with ⟨hc, hcs, _⟩
    exact ⟨hc.continuous, hcs⟩
  have hi1 := hint_prod hu.memLp_u hpxx1_cs.1 hpxx1_cs.2
  have hi2 := hint_prod hu.memLp_u hpx2_cs.1 hpx2_cs.2
  have hi3 : IntegrableOn (fun p => u p * φ₃ p) D0 volume :=
    hint_prod hu.memLp_u hφ₃_cd.continuous hφ₃_cs
  have hi_pT : IntegrableOn (fun p => u p * partialT ψ p) D0 volume :=
    ((hi1.neg.add (hi2.const_mul 2)).sub hi3).congr_fun
      (fun p hp => by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; rw [hpT_decomp p hp]; ring)
      isOpen_D0.measurableSet
  have hi_dt : IntegrableOn (fun p => hu.dt p * ψ p) D0 volume :=
    hint_prod hu.memLp_dt hψ_cd.continuous hψ_cs
  have hibp : ∫ p in D0, u p * partialT ψ p =
      -(∫ p in D0, hu.dxx 0 0 p * φ₁ p) - 2 * (∫ p in D0, hu.dx 0 p * φ₂ p) -
        (∫ p in D0, u p * φ₃ p) := by
    have hcongr : ∫ p in D0, u p * partialT ψ p =
        ∫ p in D0, (-(u p * partialX 0 (partialX 0 φ₁) p) +
          2 * (u p * partialX 0 φ₂ p) - u p * φ₃ p) :=
      setIntegral_congr_fun isOpen_D0.measurableSet fun p hp => by rw [hpT_decomp p hp]; ring
    have hsub1 : ∫ p in D0, (-(u p * partialX 0 (partialX 0 φ₁) p) +
        2 * (u p * partialX 0 φ₂ p) - u p * φ₃ p) =
        (∫ p in D0, (-(u p * partialX 0 (partialX 0 φ₁) p) + 2 * (u p * partialX 0 φ₂ p))) -
          ∫ p in D0, u p * φ₃ p :=
      integral_sub (hi1.neg.add (hi2.const_mul 2)) hi3
    have hadd1 : ∫ p in D0, (-(u p * partialX 0 (partialX 0 φ₁) p) +
        2 * (u p * partialX 0 φ₂ p)) =
        (∫ p in D0, -(u p * partialX 0 (partialX 0 φ₁) p)) +
          ∫ p in D0, 2 * (u p * partialX 0 φ₂ p) :=
      integral_add hi1.neg (hi2.const_mul 2)
    rw [hcongr, hsub1, hadd1, integral_neg, integral_const_mul,
      hu.weak_dxx 0 0 φ₁ hφ₁_cd hφ₁_cs hφ₁_sub,
      hu.weak_dx 0 φ₂ hφ₂_cd hφ₂_cs hφ₂_sub]
    ring
  have hθ_bd : ∀ t : ℝ, |theta k t| ≤ M₁ := fun t => by
    simp only [theta]; split_ifs
    · exact hbd₁ _
    · simpa using hM₁
  have hsupp_θ : ∀ (F : ℝ → ℝ), (∀ s : ℝ, 1 / 2 ≤ |s| → F s = 0) →
      ∀ p ∈ D0, F (p.1.ofLp 0) * bump1 (p.1.ofLp 1) * theta k p.2 ≠ 0 →
      |p.1.ofLp 0| ≤ 1 / 2 ∧ |p.1.ofLp 1| ≤ 1 / 2 ∧ p.2 ≤ 1 / (2 * (k : ℝ) ^ 2) := by
    intro F hFs p _ hne
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; push Not at h; exact hne (by simp [hFs _ h.le])
    · by_contra h; push Not at h; exact hne (by simp [bump1_eq_zero h.le])
    · by_contra h; push Not at h
      have hnot : p.2 ∉ Icc (1 / (4 * (k : ℝ) ^ 2)) (1 / (2 * (k : ℝ) ^ 2)) :=
        fun hm => not_le_of_gt h hm.2
      exact hne (by simp [theta_eq_zero_outside hk1 hnot])
  have hmul_abs : ∀ {a b c A B : ℝ}, |a| ≤ A → |b| ≤ 1 → |c| ≤ B → 0 ≤ A → 0 ≤ B →
      |a * b * c| ≤ A * B := fun {a b c A B} ha hb hc hA _ => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg a) hb |> fun h => h.trans ha)
      hc (abs_nonneg c) hA
  have hb_abs : ∀ s : ℝ, |bump1 s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (bump1_nonneg s)]; exact bump1_le_one s
  rcases h21_components_le hu with ⟨hc_u, hc_dx, hc_dxx, hc_dt⟩
  have hb1 : |∫ p in D0, hu.dxx 0 0 p * φ₁ p| ≤ M₁ / (k : ℝ) * h21Norm hu :=
    (abs_integral_mul_le_div_k hk1 (φ := φ₁) (hu.memLp_dxx 0 0) hφ₁_cd.continuous hM₁
      (fun p => by
        have hF1 : |F₁ (p.1.ofLp 0)| ≤ 1 := by
          dsimp only [F₁]; rw [abs_mul]
          exact mul_le_one₀ (hb_abs _) (abs_nonneg _) (Real.abs_sin_le_one _)
        simpa [φ₁] using hmul_abs hF1 (hb_abs _) (hθ_bd _) zero_le_one hM₁)
      (hsupp_θ F₁ fun s hs => by simp [F₁, bump1_eq_zero hs])).trans
      (mul_le_mul_of_nonneg_left hc_dxx (div_nonneg hM₁ hkpos.le))
  have hb2 : |∫ p in D0, hu.dx 0 p * φ₂ p| ≤ (M₁ * M₁) / (k : ℝ) * h21Norm hu :=
    (abs_integral_mul_le_div_k hk1 (φ := φ₂) (hu.memLp_dx 0) hφ₂_cd.continuous (by positivity)
      (fun p => hmul_abs
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          |>.trans (hbd₁ _))
        (hb_abs _) (hθ_bd _) hM₁ hM₁)
      (hsupp_θ F₂ fun s hs => by simp [F₂, hdb_supp s hs])).trans
      (mul_le_mul_of_nonneg_left hc_dx (by positivity))
  have hb3 : |∫ p in D0, u p * φ₃ p| ≤ (M₂ * M₁) / (k : ℝ) * h21Norm hu :=
    (abs_integral_mul_le_div_k hk1 (φ := φ₃) hu.memLp_u hφ₃_cd.continuous (by positivity)
      (fun p => hmul_abs
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          |>.trans (hbd₂ _))
        (hb_abs _) (hθ_bd _) hM₂ hM₁)
      (hsupp_θ F₃ fun s hs => by simp [F₃, hddb_supp s hs])).trans
      (mul_le_mul_of_nonneg_left hc_u (by positivity))
  have hb4 : |∫ p in D0, hu.dt p * ψ p| ≤ 1 / (k : ℝ) * h21Norm hu :=
    (abs_integral_mul_le_div_k hk1 (φ := ψ) hu.memLp_dt hψ_cd.continuous zero_le_one
      (fun p => by
        have hF1 : |F₁ (p.1.ofLp 0)| ≤ 1 := by
          dsimp only [F₁]; rw [abs_mul]
          exact mul_le_one₀ (hb_abs _) (abs_nonneg _) (Real.abs_sin_le_one _)
        simpa [ψ] using hmul_abs hF1 (hb_abs _) (hb_abs _) zero_le_one zero_le_one)
      (fun p _ hne => by
        rcases hψ_ts (subset_closure hne) with ⟨h0, h1, ht⟩
        exact ⟨h0, h1, (le_abs_self p.2).trans ht⟩)).trans
      (mul_le_mul_of_nonneg_left hc_dt (by positivity))
  have htot : |∫ p in D0, (u p * partialT ψ p + hu.dt p * ψ p)| ≤
      K / (k : ℝ) * h21Norm hu := by
    rw [integral_add hi_pT hi_dt, hibp]
    have htri : |-(∫ p in D0, hu.dxx 0 0 p * φ₁ p) - 2 * (∫ p in D0, hu.dx 0 p * φ₂ p) -
        (∫ p in D0, u p * φ₃ p) + ∫ p in D0, hu.dt p * ψ p| ≤
        |∫ p in D0, hu.dxx 0 0 p * φ₁ p| + 2 * |∫ p in D0, hu.dx 0 p * φ₂ p| +
          |∫ p in D0, u p * φ₃ p| + |∫ p in D0, hu.dt p * ψ p| := by
      have t1 := abs_add_le
        (-(∫ p in D0, hu.dxx 0 0 p * φ₁ p) - 2 * (∫ p in D0, hu.dx 0 p * φ₂ p) -
          (∫ p in D0, u p * φ₃ p))
        (∫ p in D0, hu.dt p * ψ p)
      have t2 := abs_sub
        (-(∫ p in D0, hu.dxx 0 0 p * φ₁ p) - 2 * (∫ p in D0, hu.dx 0 p * φ₂ p))
        (∫ p in D0, u p * φ₃ p)
      have t3 := abs_sub
        (-(∫ p in D0, hu.dxx 0 0 p * φ₁ p))
        (2 * (∫ p in D0, hu.dx 0 p * φ₂ p))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t3
      linarith
    have hsum : M₁ / (k : ℝ) * h21Norm hu + 2 * ((M₁ * M₁) / (k : ℝ) * h21Norm hu) +
        (M₂ * M₁) / (k : ℝ) * h21Norm hu + 1 / (k : ℝ) * h21Norm hu =
        K / (k : ℝ) * h21Norm hu := by simp only [K]; ring
    linarith
  have hlow : (1 : ℝ) / 16 ≤ K / (k : ℝ) * (2 * C) :=
    (hrhs.trans htot).trans (mul_le_mul_of_nonneg_left hnorm_le (div_nonneg hKpos.le hkpos.le))
  have hmul_k : (k : ℝ) ≤ 32 * K * C := by
    have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 16 * (k : ℝ))
    have hl : 16 * (k : ℝ) * (1 / 16) = (k : ℝ) := by ring
    have hr : 16 * (k : ℝ) * (K / (k : ℝ) * (2 * C)) = 32 * K * C := by field_simp; ring
    linarith
  have hgt : 32 * K * C < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk_gt
  linarith

end OMA.P_mo_206376

/-- Disproof of the uniform anisotropic Sobolev trace-extension question from MO 206376. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206376.main) :=
  OMA.P_mo_206376.main_disproof
