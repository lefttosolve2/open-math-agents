import OMAStatements.S_mo_396520
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
open Filter MeasureTheory Metric Set

namespace Mo396520

private abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

private lemma top_enat_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

private lemma one_le_top_enat : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

private lemma two_le_top_enat : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

private lemma real_asm_inv {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => (f x)⁻¹) μ :=
  hf.aemeasurable.inv.aestronglyMeasurable

-- Section 1: C^1 log-truncation and its antiderivative

private def hat (u : ℝ) : ℝ := max 0 (1 - |u|)

private lemma hat_cont : Continuous hat :=
  continuous_const.max (continuous_const.sub continuous_abs)

private lemma hat_nonneg (u : ℝ) : 0 ≤ hat u := le_max_left _ _

private lemma hat_le_one (u : ℝ) : hat u ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (abs_nonneg u))

private lemma hat_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : hat u = 0 :=
  max_eq_left (sub_nonpos.mpr hu)

private lemma hat_div_tendsto (u : ℝ) :
    Tendsto (fun M : ℝ => hat (u / M)) atTop (nhds 1) := by
  have h0 : Tendsto (fun M : ℝ => u / M) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : hat 0 = 1 := by simp [hat]
  exact h1 ▸ (hat_cont.tendsto 0).comp h0

private noncomputable def gTrunc (M u : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..u, hat (τ / M)

private lemma gTrunc_hasDerivAt (M u : ℝ) :
    HasDerivAt (gTrunc M) (hat (u / M)) u := by
  have hc : Continuous (fun τ : ℝ => hat (τ / M)) :=
    hat_cont.comp (continuous_id.div_const M)
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 u) (hc.stronglyMeasurableAtFilter volume (nhds u)) hc.continuousAt

private lemma gTrunc_contDiff (M : ℝ) : ContDiff ℝ 1 (gTrunc M) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun u => (gTrunc_hasDerivAt M u).differentiableAt, by
      have h : deriv (gTrunc M) = fun u => hat (u / M) :=
        funext fun u => (gTrunc_hasDerivAt M u).deriv
      rw [h]
      exact hat_cont.comp (continuous_id.div_const M)⟩

private lemma abs_gTrunc_le_abs (M u : ℝ) : |gTrunc M u| ≤ |u| := by
  have h1 : ‖∫ τ in (0 : ℝ)..u, hat (τ / M)‖ ≤ (1 : ℝ) * |u - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hat_nonneg _)]
      exact hat_le_one _
  simpa [gTrunc, Real.norm_eq_abs] using h1

private lemma abs_gTrunc_le_bound {M : ℝ} (hM : 0 < M) (u : ℝ) : |gTrunc M u| ≤ M := by
  have hpos : ∀ w ≥ 0, |gTrunc M w| ≤ M := by
    intro w hw
    rcases le_or_gt w M with hle | hgt
    · exact (abs_gTrunc_le_abs M w).trans (by rwa [abs_of_nonneg hw])
    · have hc : Continuous (fun τ : ℝ => hat (τ / M)) :=
        hat_cont.comp (continuous_id.div_const M)
      have hsplit : gTrunc M w = gTrunc M M + ∫ τ in M..w, hat (τ / M) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 M) (hc.intervalIntegrable M w)).symm
      have hzero : (∫ τ in M..w, hat (τ / M)) = 0 := by
        rw [intervalIntegral.integral_of_le hgt.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => hat_eq_zero ?_
        rw [abs_of_pos (div_pos (hM.trans hτ.1) hM), one_le_div hM]
        exact hτ.1.le
      rw [hsplit, hzero, add_zero]
      exact (abs_gTrunc_le_abs M M).trans (by rw [abs_of_pos hM])
  rcases le_total 0 u with hu | hu
  · exact hpos u hu
  · have hodd : gTrunc M u = -gTrunc M (-u) := by
      unfold gTrunc
      have h := intervalIntegral.integral_comp_neg (fun τ : ℝ => hat (τ / M)) (a := 0) (b := -u)
      have hev : ∀ τ : ℝ, hat (-τ / M) = hat (τ / M) := fun τ => by
        simp [hat, neg_div, abs_neg]
      simp_rw [hev, neg_zero, neg_neg] at h
      rw [h, intervalIntegral.integral_symm 0 u, neg_neg]
    rw [hodd, abs_neg]
    exact hpos (-u) (neg_nonneg.mpr hu)

private lemma gTrunc_tendsto (u : ℝ) :
    Tendsto (fun m : ℕ => gTrunc ((m : ℝ) + 1) u) atTop (nhds u) := by
  have hconv : Tendsto (fun m : ℕ => ∫ τ in (0 : ℝ)..u, hat (τ / ((m : ℝ) + 1)))
      atTop (nhds (∫ _ in (0 : ℝ)..u, (1 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun _ =>
        (hat_cont.comp (continuous_id.div_const _)).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hat_nonneg _)]
        exact hat_le_one _
    · refine Eventually.of_forall fun τ _ => (hat_div_tendsto τ).comp ?_
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [gTrunc] using hconv

private noncomputable def phiTrunc (M r q : ℝ) : ℝ :=
  ∫ σ in q..r, gTrunc M (Real.log (σ / q))

private noncomputable def remTrunc (M r q : ℝ) : ℝ :=
  ∫ σ in q..r, hat (Real.log (σ / q) / M)

private lemma gTrunc_log_contOn (M : ℝ) {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun σ : ℝ => gTrunc M (Real.log (σ / q))) (Ioi 0) :=
  (gTrunc_contDiff M).continuous.comp_continuousOn
    (Real.continuousOn_log.comp (continuousOn_id.div_const q)
      fun _ hσ => (div_pos hσ hq).ne')

private lemma hat_log_contOn (M : ℝ) {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun σ : ℝ => hat (Real.log (σ / q) / M)) (Ioi 0) :=
  hat_cont.comp_continuousOn
    ((Real.continuousOn_log.comp (continuousOn_id.div_const q)
      fun _ hσ => (div_pos hσ hq).ne').div_const M)

private lemma uIcc_subset_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    uIcc a b ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le (lt_min ha hb) hx.1

private lemma phiTrunc_hasDerivAt (M : ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    HasDerivAt (fun z => phiTrunc M z q) (gTrunc M (Real.log (r / q))) r := by
  have hc := gTrunc_log_contOn M hq
  have hopen : Ioi (0 : ℝ) ∈ nhds r := Ioi_mem_nhds hr
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (uIcc_subset_Ioi hq hr)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hc.continuousAt hopen)

private lemma phiTrunc_lipschitz {M r₁ r₂ q : ℝ} (hM : 0 < M)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hq : 0 < q) :
    |phiTrunc M r₁ q - phiTrunc M r₂ q| ≤ M * |r₁ - r₂| := by
  have hc := gTrunc_log_contOn M hq
  have hsub : phiTrunc M r₁ q - phiTrunc M r₂ q =
      ∫ σ in r₂..r₁, gTrunc M (Real.log (σ / q)) := by
    rw [phiTrunc, phiTrunc, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (uIcc_subset_Ioi hq hr₂)).intervalIntegrable)
      ((hc.mono (uIcc_subset_Ioi hr₂ hr₁)).intervalIntegrable)).symm
  rw [hsub]
  have hbd : ‖∫ σ in r₂..r₁, gTrunc M (Real.log (σ / q))‖ ≤ M * |r₁ - r₂| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun σ _ =>
      (Real.norm_eq_abs _).trans_le (abs_gTrunc_le_bound hM _)
  simpa [Real.norm_eq_abs] using hbd

private lemma abs_phiTrunc_le {M r q : ℝ} (hM : 0 < M) (hr : 0 < r) (hq : 0 < q) :
    |phiTrunc M r q| ≤ M * |r - q| := by
  have h0 : phiTrunc M q q = 0 := by simp [phiTrunc]
  simpa [h0] using phiTrunc_lipschitz hM hr hq hq

private lemma phiTrunc_eq_sub_rem {M r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    phiTrunc M r q = r * gTrunc M (Real.log (r / q)) - remTrunc M r q := by
  let F : ℝ → ℝ := fun z =>
    phiTrunc M z q - (z * gTrunc M (Real.log (z / q)) - remTrunc M z q)
  have hderiv : ∀ z : ℝ, 0 < z → HasDerivAt F 0 z := by
    intro z hz
    have h1 := phiTrunc_hasDerivAt M hz hq
    have hlog : HasDerivAt (fun w => Real.log (w / q)) z⁻¹ z := by
      have hdiv : HasDerivAt (fun w => w / q) (1 / q) z := (hasDerivAt_id z).div_const q
      have hl := hdiv.log (div_pos hz hq).ne'
      have heq : (1 / q) / (z / q) = z⁻¹ := by field_simp [hz.ne', hq.ne']
      rwa [heq] at hl
    have hg : HasDerivAt (fun w => gTrunc M (Real.log (w / q)))
        (hat (Real.log (z / q) / M) * z⁻¹) z :=
      by
      have h := (gTrunc_hasDerivAt M (Real.log (z / q))).scomp z hlog
      rw [smul_eq_mul, mul_comm] at h
      exact h
    have h2 : HasDerivAt (fun w => w * gTrunc M (Real.log (w / q)))
        (gTrunc M (Real.log (z / q)) + hat (Real.log (z / q) / M)) z := by
      have hm := (hasDerivAt_id z).mul hg
      have heq : 1 * gTrunc M (Real.log (z / q)) + z * (hat (Real.log (z / q) / M) * z⁻¹) =
          gTrunc M (Real.log (z / q)) + hat (Real.log (z / q) / M) := by
        field_simp [hz.ne']
      exact heq ▸ hm
    have hc := hat_log_contOn M hq
    have h3 : HasDerivAt (fun w => remTrunc M w q) (hat (Real.log (z / q) / M)) z :=
      intervalIntegral.integral_hasDerivAt_right
        ((hc.mono (uIcc_subset_Ioi hq hz)).intervalIntegrable)
        (hc.stronglyMeasurableAtFilter isOpen_Ioi z hz)
        (hc.continuousAt (Ioi_mem_nhds hz))
    have htot := h1.sub (h2.sub h3)
    have h0 : gTrunc M (Real.log (z / q)) -
        (gTrunc M (Real.log (z / q)) + hat (Real.log (z / q) / M) -
          hat (Real.log (z / q) / M)) = 0 := by ring
    rwa [h0] at htot
  have hconst : F r = F q := by
    refine Convex.is_const_of_fderivWithin_eq_zero (convex_Ioi (0 : ℝ))
      (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_) hr hq
    rw [fderivWithin_eq_fderiv (isOpen_Ioi.uniqueDiffWithinAt hz)
      (hderiv z hz).differentiableAt, (hderiv z hz).hasFDerivAt.fderiv]
    ext
    simp
  have hFq : F q = 0 := by
    simp [F, phiTrunc, remTrunc, div_self hq.ne', gTrunc]
  exact sub_eq_zero.mp (hconst.trans hFq)

private lemma abs_remTrunc_le (M r q : ℝ) : |remTrunc M r q| ≤ |r - q| := by
  have hbd : ‖∫ σ in q..r, hat (Real.log (σ / q) / M)‖ ≤ (1 : ℝ) * |r - q| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun σ _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hat_nonneg _)]
      exact hat_le_one _
  simpa [remTrunc, Real.norm_eq_abs] using hbd

private lemma remTrunc_tendsto {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    Tendsto (fun m : ℕ => remTrunc ((m : ℝ) + 1) r q) atTop (nhds (r - q)) := by
  have hsub : uIoc q r ⊆ Ioi 0 := uIoc_subset_uIcc.trans (uIcc_subset_Ioi hq hr)
  have hconv : Tendsto (fun m : ℕ => ∫ σ in q..r, hat (Real.log (σ / q) / ((m : ℝ) + 1)))
      atTop (nhds (∫ _ in q..r, (1 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun _ =>
        ((hat_log_contOn _ hq).mono hsub).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hat_nonneg _)]
        exact hat_le_one _
    · refine Eventually.of_forall fun _ _ => (hat_div_tendsto _).comp ?_
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [remTrunc] using hconv

-- Section 2: Compact-support C^1 integration by parts on R^d and spatial cutoffs

private lemma integral_fderiv_eq_zero_of_cpt {d : ℕ} {F : Euc d → ℝ}
    (hF : ContDiff ℝ 1 F) (hcpt : HasCompactSupport F) (i : Fin d) :
    (∫ x, fderiv ℝ F x (EuclideanSpace.single i 1)) = 0 := by
  let ei : Euc d := EuclideanSpace.single i 1
  have hei : ‖ei‖ = 1 := by simp [ei]
  obtain ⟨R0, hR0⟩ := hcpt.isCompact.isBounded.subset_closedBall (0 : Euc d)
  let R : ℝ := max R0 1
  have hsupp : tsupport F ⊆ closedBall 0 R :=
    hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hK : IsCompact (closedBall (0 : Euc d) (R + 2)) := isCompact_closedBall 0 (R + 2)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF.continuous_fderiv one_ne_zero).continuousOn
  let M : ℝ := max C 0
  have hzero : ∀ n : ℕ, (∫ x, (F (x + ((n : ℝ) + 2)⁻¹ • ei) - F x) / ((n : ℝ) + 2)⁻¹) = 0 := by
    intro n
    have hFI : Integrable F := hF.continuous.integrable_of_hasCompactSupport hcpt
    have hFI' : Integrable (fun x => F (x + ((n : ℝ) + 2)⁻¹ • ei)) :=
      hFI.comp_add_right _
    simp_rw [div_eq_inv_mul]
    rw [integral_const_mul, integral_sub hFI' hFI, integral_add_right_eq_self F, sub_self, mul_zero]
  have htend : Tendsto
      (fun n : ℕ => ∫ x, (F (x + ((n : ℝ) + 2)⁻¹ • ei) - F x) / ((n : ℝ) + 2)⁻¹)
      atTop (nhds (∫ x, fderiv ℝ F x ei)) := by
    let bound : Euc d → ℝ := (closedBall 0 (R + 1)).indicator (fun _ => M)
    have hbound_int : Integrable bound :=
      (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun _ =>
        (((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous).div_const
          _).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
      set h : ℝ := ((n : ℝ) + 2)⁻¹
      have hh_pos : 0 < h := inv_pos.mpr (by positivity)
      have hh_le : h ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      by_cases hx : x ∈ closedBall (0 : Euc d) (R + 1)
      · simp only [bound, indicator_of_mem hx]
        have hsub : closedBall x 1 ⊆ closedBall (0 : Euc d) (R + 2) := by
          intro z hz
          rw [mem_closedBall_zero_iff] at hx ⊢
          rw [mem_closedBall, dist_eq_norm] at hz
          calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
            _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
            _ ≤ 1 + (R + 1) := add_le_add hz hx
            _ = R + 2 := by ring
        have hmvt : ‖F (x + h • ei) - F x‖ ≤ M * ‖(x + h • ei) - x‖ := by
          refine Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ => (hF.differentiable one_ne_zero).differentiableAt)
            (fun z hz => (hC z (hsub hz)).trans (le_max_left _ _))
            (convex_closedBall x 1) (mem_closedBall_self zero_le_one) ?_
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hei, mul_one,
            Real.norm_of_nonneg hh_pos.le]
          exact hh_le
        rw [add_sub_cancel_left, norm_smul, hei, mul_one, Real.norm_of_nonneg hh_pos.le] at hmvt
        rw [norm_div, Real.norm_of_nonneg hh_pos.le, div_le_iff₀ hh_pos]
        exact hmvt
      · simp only [bound, indicator_of_notMem hx]
        have hx_out : x ∉ tsupport F := fun hm =>
          hx (closedBall_subset_closedBall (by linarith) (hsupp hm))
        have hxh_out : x + h • ei ∉ tsupport F := by
          intro hm
          apply hx
          have h1 : ‖x + h • ei‖ ≤ R := mem_closedBall_zero_iff.mp (hsupp hm)
          rw [mem_closedBall_zero_iff]
          have h2 : ‖x‖ ≤ ‖x + h • ei‖ + ‖h • ei‖ := by
            simpa using norm_sub_le (x + h • ei) (h • ei)
          rw [norm_smul, hei, mul_one, Real.norm_of_nonneg hh_pos.le] at h2
          linarith
        rw [image_eq_zero_of_notMem_tsupport hxh_out, image_eq_zero_of_notMem_tsupport hx_out,
          sub_self, zero_div, norm_zero]
    · refine Eventually.of_forall fun x => ?_
      have hd : HasDerivAt (fun t : ℝ => F (x + t • ei)) (fderiv ℝ F x ei) 0 := by
        have h1 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • ei) := by
          simpa using (hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ => x + t • ei) ei 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
        exact h1.comp_hasDerivAt 0 h2
      have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ =>
          Set.mem_compl_singleton_iff.mpr (inv_pos.mpr (by positivity)).ne'⟩
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hseq
      refine hslope.congr fun n => ?_
      simp [Function.comp, smul_eq_mul, div_eq_inv_mul]
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n => (hzero n).symm)

private lemma ibp_coord {d : ℕ} {u v : Euc d → ℝ}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) (hv : ContDiff ℝ 1 v) (i : Fin d) :
    (∫ x, u x * fderiv ℝ v x (EuclideanSpace.single i 1)) =
      -∫ x, fderiv ℝ u x (EuclideanSpace.single i 1) * v x := by
  let ei : Euc d := EuclideanSpace.single i 1
  have h0 := integral_fderiv_eq_zero_of_cpt (F := fun y => u y * v y) (hu.mul hv) huc.mul_right i
  have hpt : ∀ x, fderiv ℝ (fun y => u y * v y) x ei =
      u x * fderiv ℝ v x ei + fderiv ℝ u x ei * v x := by
    intro x
    have hdu := (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt (x := x)
    have hdv := (hv.differentiable one_ne_zero).differentiableAt.hasFDerivAt (x := x)
    have hdm : fderiv ℝ (fun y => u y * v y) x = u x • fderiv ℝ v x + v x • fderiv ℝ u x :=
      (hdu.mul hdv).fderiv
    rw [hdm]
    change u x * fderiv ℝ v x ei + v x * fderiv ℝ u x ei = _
    ring
  have h0' : (∫ x, (u x * fderiv ℝ v x ei + fderiv ℝ u x ei * v x)) = 0 :=
    (integral_congr_ae (Eventually.of_forall fun x => (hpt x).symm)).trans h0
  have hi1 : Integrable (fun x => u x * fderiv ℝ v x ei) :=
    (hu.continuous.mul ((hv.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport huc.mul_right
  have hi2 : Integrable (fun x => fderiv ℝ u x ei * v x) :=
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hv.continuous).integrable_of_hasCompactSupport (((huc.fderiv ℝ).comp_left (g :=
        fun L : Euc d →L[ℝ] ℝ => L ei) rfl).mul_right)
  rw [integral_add hi1 hi2] at h0'
  linarith

private lemma gradient_coord {d : ℕ} {f : Euc d → ℝ} {x : Euc d}
    (i : Fin d) : gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h : inner ℝ (gradient f x) (EuclideanSpace.single i 1) =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at h
  exact h

private lemma gradient_log_eq {d : ℕ} {R : Euc d → ℝ}
    (hR : ContDiff ℝ (⊤ : ℕ∞) R) (hpos : ∀ x, 0 < R x) (x : Euc d) :
    gradient (fun y => Real.log (R y)) x = (R x)⁻¹ • gradient R x := by
  have hd : DifferentiableAt ℝ R x := (hR.differentiable top_enat_ne_zero).differentiableAt
  have hdl : HasFDerivAt (fun y => Real.log (R y)) ((R x)⁻¹ • fderiv ℝ R x) x :=
    hd.hasFDerivAt.log (hpos x).ne'
  ext i
  rw [gradient_coord i, hdl.fderiv, smul_apply, smul_eq_mul]
  change _ = (R x)⁻¹ * gradient R x i
  rw [gradient_coord i]

private noncomputable def bump12 (d : ℕ) : ContDiffBump (0 : Euc d) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def cutN (d : ℕ) (N : ℝ) (x : Euc d) : ℝ :=
  bump12 d (N⁻¹ • x)

private lemma cutN_props (d : ℕ) :
    ∃ Cψ : ℝ, 0 ≤ Cψ ∧
      (∀ N > 0, ContDiff ℝ (⊤ : ℕ∞) (cutN d N)) ∧
      (∀ N > 0, ∀ x, 0 ≤ cutN d N x ∧ cutN d N x ≤ 1) ∧
      (∀ N > 0, ∀ x : Euc d, ‖x‖ ≤ N → cutN d N x = 1) ∧
      (∀ N > 0, tsupport (cutN d N) ⊆ closedBall 0 (2 * N)) ∧
      (∀ N > 0, HasCompactSupport (cutN d N)) ∧
      (∀ N > 0, ∀ x, ‖gradient (cutN d N) x‖ ≤ Cψ / N) ∧
      (∀ x, Tendsto (fun n : ℕ => cutN d ((n : ℝ) + 1) x) atTop (nhds 1)) := by
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (bump12 d) := (bump12 d).contDiff
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : Euc d) 3).exists_bound_of_continuousOn
    (hb_cd.continuous_fderiv top_enat_ne_zero).continuousOn
  have hsupp_sub : ∀ N > 0, Function.support (cutN d N) ⊆ closedBall 0 (2 * N) := by
    intro N hN x hx
    have hmem : N⁻¹ • x ∈ Function.support (bump12 d) := hx
    rw [(bump12 d).support_eq, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hN.le)] at hmem
    have hr : (bump12 d).rOut = 2 := rfl
    rw [hr, inv_mul_lt_iff₀ hN, mul_comm] at hmem
    exact mem_closedBall_zero_iff.mpr hmem.le
  refine ⟨max C0 0, le_max_right _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N _
    exact hb_cd.comp (contDiff_id.const_smul N⁻¹)
  · intro N _ x
    exact ⟨(bump12 d).nonneg' _, (bump12 d).le_one⟩
  · intro N hN x hx
    refine (bump12 d).one_of_mem_closedBall ?_
    change ‖N⁻¹ • x - 0‖ ≤ 1
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le), inv_mul_le_iff₀ hN,
      mul_one]
    exact hx
  · exact fun N hN => closure_minimal (hsupp_sub N hN) isClosed_closedBall
  · exact fun N hN => HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (2 * N)) (hsupp_sub N hN)
  · intro N hN x
    have hbd : ‖fderiv ℝ (bump12 d) (N⁻¹ • x)‖ ≤ max C0 0 := by
      by_cases hy : N⁻¹ • x ∈ closedBall (0 : Euc d) 3
      · exact (hC0 _ hy).trans (le_max_left _ _)
      · have hout : N⁻¹ • x ∉ tsupport (bump12 d) := by
          rw [(bump12 d).tsupport_eq]
          intro hm
          have hr : (bump12 d).rOut = 2 := rfl
          rw [hr] at hm
          exact hy (closedBall_subset_closedBall (by norm_num) hm)
        have hout' : N⁻¹ • x ∉ tsupport (fderiv ℝ (bump12 d)) :=
          fun hm => hout (tsupport_fderiv_subset ℝ hm)
        rw [image_eq_zero_of_notMem_tsupport hout', norm_zero]
        exact le_max_right _ _
    have hlin : HasFDerivAt (fun z : Euc d => N⁻¹ • z)
        (N⁻¹ • ContinuousLinearMap.id ℝ (Euc d)) x :=
      (hasFDerivAt_id x).const_smul N⁻¹
    have hcomp : HasFDerivAt (cutN d N)
        ((fderiv ℝ (bump12 d) (N⁻¹ • x)).comp (N⁻¹ • ContinuousLinearMap.id ℝ (Euc d))) x :=
      ((hb_cd.differentiable top_enat_ne_zero).differentiableAt.hasFDerivAt).comp x hlin
    have hgn : ‖gradient (cutN d N) x‖ = ‖fderiv ℝ (cutN d N) x‖ := by
      simp [gradient]
    rw [hgn, hcomp.fderiv, div_eq_mul_inv]
    calc ‖(fderiv ℝ (bump12 d) (N⁻¹ • x)).comp (N⁻¹ • ContinuousLinearMap.id ℝ (Euc d))‖
        ≤ ‖fderiv ℝ (bump12 d) (N⁻¹ • x)‖ * ‖N⁻¹ • ContinuousLinearMap.id ℝ (Euc d)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max C0 0 * N⁻¹ := by
          refine mul_le_mul hbd ?_ (norm_nonneg _) (le_max_right _ _)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
          exact mul_le_of_le_one_right (inv_nonneg.mpr hN.le) ContinuousLinearMap.norm_id_le
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : ‖x‖ ≤ (n : ℝ) + 1 :=
      (Nat.le_ceil ‖x‖).trans (by exact_mod_cast Nat.le_succ_of_le hn)
    symm
    refine (bump12 d).one_of_mem_closedBall ?_
    change ‖((n : ℝ) + 1)⁻¹ • x - 0‖ ≤ 1
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos, mul_one]
    exact hle

-- Section 3: Generic L^1 and L^2 mollification on any finite-dimensional real normed space

private noncomputable def bumpOf {E : Type*} [NormedAddCommGroup E] (δ : ℝ) :
    ContDiffBump (0 : E) :=
  ⟨if 0 < δ then δ / 2 else 1, if 0 < δ then δ else 2,
    by split_ifs with h <;> linarith, by split_ifs with h <;> linarith⟩

private lemma bumpOf_rOut {E : Type*} [NormedAddCommGroup E] {δ : ℝ} (hδ : 0 < δ) :
    (bumpOf (E := E) δ).rOut = δ := if_pos hδ

private noncomputable def molX (d : ℕ) (δ : ℝ) : Euc d → ℝ :=
  (bumpOf (E := Euc d) δ).normed volume

private noncomputable def molT (δ : ℝ) : ℝ → ℝ :=
  (bumpOf (E := ℝ) δ).normed volume

private lemma conv_abs_prod_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} (hK_cont : Continuous K) (hK_cpt : HasCompactSupport K) (hK_nn : ∀ z, 0 ≤ K z)
    {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : E × E => K p.2 * f (p.1 - p.2)) (μ.prod μ) := by
  have hKi : Integrable K μ := hK_cont.integrable_of_hasCompactSupport hK_cpt
  have hmp_sub : MeasurePreserving (fun p : E × E => (p.1 - p.2, p.2)) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_sub_prod μ μ
  have hasm : AEStronglyMeasurable (fun p : E × E => K p.2 * f (p.1 - p.2)) (μ.prod μ) :=
    (hK_cont.comp continuous_snd).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν :=
          μ)).comp hmp_sub.quasiMeasurePreserving))
  refine (integrable_prod_iff' hasm).mpr ?_
  refine ⟨Eventually.of_forall fun y => (hf.comp_sub_right y).const_mul (K y), ?_⟩
  have heq : (fun y => ∫ x, ‖K y * f (x - y)‖ ∂μ) = fun y => K y * ∫ x, ‖f x‖ ∂μ := by
    ext y
    simp_rw [norm_mul, Real.norm_of_nonneg (hK_nn y)]
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖) y]
  rw [heq]
  exact hKi.mul_const _

private lemma conv_eq_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (K f : E → ℝ) (x : E) :
    (∫ y, K (x - y) * f y ∂μ) = ∫ y, K y * f (x - y) ∂μ := by
  have h := integral_sub_left_eq_self (fun y => K (x - y) * f y) μ x
  simpa only [sub_sub_cancel] using h.symm

private lemma kernel_conv_l1_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} (hK_cont : Continuous K) (hK_cpt : HasCompactSupport K)
    (hK_nn : ∀ z, 0 ≤ K z) (hK_int : ∫ z, K z ∂μ = 1)
    {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => ∫ y, K (x - y) * f y ∂μ) μ ∧
      (∫ x, |∫ y, K (x - y) * f y ∂μ| ∂μ) ≤ ∫ x, |f x| ∂μ := by
  have hprod := conv_abs_prod_integrable μ hK_cont hK_cpt hK_nn hf
  have hprod_n := conv_abs_prod_integrable μ hK_cont hK_cpt hK_nn hf.norm
  have hint : Integrable (fun x => ∫ y, K (x - y) * f y ∂μ) μ := by
    simpa only [conv_eq_swap μ K f] using hprod.integral_prod_left
  refine ⟨hint, ?_⟩
  calc (∫ x, |∫ y, K (x - y) * f y ∂μ| ∂μ)
      ≤ ∫ x, (∫ y, K y * ‖f (x - y)‖ ∂μ) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          hprod_n.integral_prod_left (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [conv_eq_swap μ K f x, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; rw [norm_mul, Real.norm_of_nonneg (hK_nn y)]
    _ = ∫ y, (∫ x, K y * ‖f (x - y)‖ ∂μ) ∂μ := integral_integral_swap hprod_n
    _ = ∫ x, |f x| ∂μ := by
        simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖) _]
        rw [integral_mul_const, hK_int, one_mul]
        simp_rw [Real.norm_eq_abs]

private lemma kernel_conv_cpt_unif {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} {r : ℝ} (hr : r ≤ 1) (hK_cont : Continuous K)
    (hK_supp : Function.support K ⊆ ball 0 r) (hK_nn : ∀ z, 0 ≤ K z) (hK_int : ∫ z, K z ∂μ = 1)
    {g : E → ℝ} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g)
    {Rg η : ℝ} (hRg : tsupport g ⊆ closedBall 0 Rg) (hη : ∀ a b, dist a b < r → |g a - g b| ≤ η)
    (x : E) :
    |(∫ y, K (x - y) * g y ∂μ) - g x| ≤ (closedBall 0 (Rg + 1)).indicator (fun _ => η) x := by
  have hK_cpt : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
      (hK_supp.trans ball_subset_closedBall)
  have hKi : Integrable K μ := hK_cont.integrable_of_hasCompactSupport hK_cpt
  obtain ⟨Mg, hMg⟩ := hg_cpt.exists_bound_of_continuous hg_cont
  have hKg : Integrable (fun y => K y * g (x - y)) μ :=
    (hKi.mul_const Mg).mono'
      (hK_cont.mul (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_of_nonneg (hK_nn y)]
        exact mul_le_mul_of_nonneg_left (hMg _) (hK_nn y))
  rw [conv_eq_swap μ K g x]
  by_cases hx : x ∈ closedBall (0 : E) (Rg + 1)
  · rw [indicator_of_mem hx]
    have hgx : g x = ∫ y, K y * g x ∂μ := by rw [integral_mul_const, hK_int, one_mul]
    conv_lhs => rw [hgx]
    rw [← integral_sub hKg (hKi.mul_const (g x))]
    calc |∫ y, (K y * g (x - y) - K y * g x) ∂μ|
        ≤ ∫ y, K y * η ∂μ := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hKi.mul_const η) (Eventually.of_forall fun y => ?_)
          dsimp only; rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hK_nn y), Real.norm_eq_abs]
          by_cases hm : y ∈ Function.support K
          · have hy : dist (x - y) x < r := by
              simpa [dist_eq_norm] using mem_ball_zero_iff.mp (hK_supp hm)
            exact mul_le_mul_of_nonneg_left (hη _ _ hy) (hK_nn y)
          · simp only [Function.mem_support, not_not] at hm
            rw [hm, zero_mul, zero_mul]
      _ = η := by rw [integral_mul_const, hK_int, one_mul]
  · rw [indicator_of_notMem hx]
    have hgx0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      hx (closedBall_subset_closedBall (by linarith) (hRg hm))
    have hi0 : (∫ y, K y * g (x - y) ∂μ) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hm : y ∈ Function.support K
      · have hyr : ‖y‖ < r := mem_ball_zero_iff.mp (hK_supp hm)
        have hgy0 : g (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun hgy => hx (by
          rw [mem_closedBall_zero_iff]
          have h1 : ‖x - y‖ ≤ Rg := mem_closedBall_zero_iff.mp (hRg hgy)
          have h2 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
          linarith)
        change K y * g (x - y) = 0; rw [hgy0, mul_zero]
      · simp only [Function.mem_support, not_not] at hm
        change K y * g (x - y) = 0; rw [hm, zero_mul]
    rw [hi0, hgx0, sub_self, abs_zero]

private lemma kernel_conv_l1_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : ℕ → E → ℝ} {r : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_tend : Tendsto r atTop (nhds 0))
    (hK_cont : ∀ n, Continuous (K n))
    (hK_supp : ∀ n, Function.support (K n) ⊆ ball 0 (r n))
    (hK_nn : ∀ n z, 0 ≤ K n z) (hK_int : ∀ n, ∫ z, K n z ∂μ = 1)
    {f : E → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ x, |(∫ y, K n (x - y) * f y ∂μ) - f x| ∂μ) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg_cpt, hg_diff, hg_cont, hgi⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by linarith)
  obtain ⟨Rg, hRg⟩ := hg_cpt.isCompact.isBounded.subset_closedBall (0 : E)
  let B : Set E := closedBall 0 (Rg + 1)
  have hBfin : μ B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hBpos : 0 < (μ B).toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  let η0 : ℝ := (ε / 3) / ((μ B).toReal + 1)
  have huc := Metric.uniformContinuous_iff.mp (hg_cpt.uniformContinuous_of_continuous hg_cont)
  obtain ⟨δ0, hδ0, hδg⟩ := huc η0 (div_pos (by linarith) hBpos)
  have hev : ∀ᶠ n in atTop, r n < min δ0 1 :=
    hr_tend.eventually (gt_mem_nhds (lt_min hδ0 zero_lt_one))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0, fun n hn => ?_⟩
  have hrn := hN0 n hn
  have hK_cpt : HasCompactSupport (K n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r n))
      ((hK_supp n).trans ball_subset_closedBall)
  have hfg : Integrable (fun x => f x - g x) μ := hf.sub hgi
  obtain ⟨hi_kfg, hle_kfg⟩ := kernel_conv_l1_le μ (hK_cont n) hK_cpt (hK_nn n) (hK_int n) hfg
  obtain ⟨MK, hMK⟩ := hK_cpt.exists_bound_of_continuous (hK_cont n)
  have hKf : ∀ x, Integrable (fun y => K n (x - y) * f y) μ := fun x =>
    (hf.norm.const_mul MK).mono'
      (((hK_cont n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK _) (norm_nonneg _))
  have hKg : ∀ x, Integrable (fun y => K n (x - y) * g y) μ := fun x =>
    (hgi.norm.const_mul MK).mono'
      (((hK_cont n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hgi.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK _) (norm_nonneg _))
  have hg_pt : ∀ x, |(∫ y, K n (x - y) * g y ∂μ) - g x| ≤ B.indicator (fun _ => η0) x :=
    kernel_conv_cpt_unif μ ((hrn.trans_le (min_le_right _ _)).le) (hK_cont n) (hK_supp n)
      (hK_nn n) (hK_int n) hg_cont hg_cpt hRg
      (fun a b hab =>
        (Real.dist_eq (g a) (g b) ▸ (hδg (hab.trans (hrn.trans_le (min_le_left _ _)))).le))
  have hi_ind : Integrable (B.indicator (fun _ => η0)) μ :=
    (integrableOn_const hBfin).integrable_indicator measurableSet_closedBall
  obtain ⟨_, _⟩ := kernel_conv_l1_le μ (hK_cont n) hK_cpt (hK_nn n) (hK_int n) hf
  have htot : (∫ x, |(∫ y, K n (x - y) * f y ∂μ) - f x| ∂μ) ≤
      (∫ x, |∫ y, K n (x - y) * (f y - g y) ∂μ| ∂μ) +
        (∫ x, B.indicator (fun _ => η0) x ∂μ) + ∫ x, |f x - g x| ∂μ := by
    have hi1 : Integrable (fun x => |∫ y, K n (x - y) * (f y - g y) ∂μ|) μ := hi_kfg.abs
    have hi3 : Integrable (fun x => |f x - g x|) μ := hfg.abs
    calc (∫ x, |(∫ y, K n (x - y) * f y ∂μ) - f x| ∂μ)
        ≤ ∫ x, ((|∫ y, K n (x - y) * (f y - g y) ∂μ| + B.indicator (fun _ => η0) x) +
            |f x - g x|) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hi1.add hi_ind).add hi3) (Eventually.of_forall fun x => ?_)
          have hsp : (∫ y, K n (x - y) * f y ∂μ) - f x =
              (∫ y, K n (x - y) * (f y - g y) ∂μ) +
                ((∫ y, K n (x - y) * g y ∂μ) - g x) - (f x - g x) := by
            simp_rw [mul_sub]
            rw [integral_sub (hKf x) (hKg x)]
            ring
          dsimp only
          calc |(∫ y, K n (x - y) * f y ∂μ) - f x|
              ≤ |(∫ y, K n (x - y) * (f y - g y) ∂μ) + ((∫ y, K n (x - y) * g y ∂μ) - g x)| +
                  |f x - g x| := by rw [hsp]; exact abs_sub _ _
            _ ≤ |∫ y, K n (x - y) * (f y - g y) ∂μ| + |(∫ y, K n (x - y) * g y ∂μ) - g x| +
                  |f x - g x| := add_le_add (abs_add_le _ _) le_rfl
            _ ≤ _ := add_le_add (add_le_add le_rfl (hg_pt x)) le_rfl
      _ = _ := by
          have h12 : Integrable (fun x =>
              |∫ y, K n (x - y) * (f y - g y) ∂μ| + B.indicator (fun _ => η0) x) μ :=
            hi1.add hi_ind
          rw [integral_add h12 hi3, integral_add hi1 hi_ind]
  have hfg_le : (∫ x, |f x - g x| ∂μ) ≤ ε / 4 := by simpa [Real.norm_eq_abs] using hg_diff
  have hind_le : (∫ x, B.indicator (fun _ => η0) x ∂μ) ≤ ε / 3 := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real]
    have h1 : (μ B).toReal / ((μ B).toReal + 1) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) hBpos.le
    calc (μ B).toReal * ((ε / 3) / ((μ B).toReal + 1))
        = (ε / 3) * ((μ B).toReal / ((μ B).toReal + 1)) := by ring
      _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ε / 3 := mul_one _
  have _ := hr_pos n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

private lemma kernel_conv_l2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : E → ℝ} (hK_cont : Continuous K) (hK_cpt : HasCompactSupport K)
    (hK_nn : ∀ z, 0 ≤ K z) (hK_int : ∫ z, K z ∂μ = 1)
    {f : E → ℝ} (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hfm : AEStronglyMeasurable f μ) :
    Integrable (fun x => (∫ y, K (x - y) * f y ∂μ) ^ 2) μ ∧
      (∫ x, (∫ y, K (x - y) * f y ∂μ) ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ := by
  have hprod2 := conv_abs_prod_integrable μ hK_cont hK_cpt hK_nn hf2
  have hKi : Integrable K μ := hK_cont.integrable_of_hasCompactSupport hK_cpt
  have hpt : ∀ x, Integrable (fun y => K y * f (x - y) ^ 2) μ →
      (∫ y, K (x - y) * f y ∂μ) ^ 2 ≤ ∫ y, K y * f (x - y) ^ 2 ∂μ := by
    intro x hfx2
    rw [conv_eq_swap μ K f x]
    set c : ℝ := ∫ y, K y * f (x - y) ∂μ
    have hKf : Integrable (fun y => K y * f (x - y)) μ := by
      refine (hKi.add hfx2).mono'
        (hK_cont.aestronglyMeasurable.mul (hfm.comp_quasiMeasurePreserving
          (by simpa only [Function.comp_def, sub_eq_add_neg] using
            (measurePreserving_add_left μ x).comp (Measure.measurePreserving_neg μ) :
            MeasurePreserving (fun y : E => x - y) μ μ).quasiMeasurePreserving))
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hK_nn y), Real.norm_eq_abs]
      have ham : |f (x - y)| ≤ 1 + f (x - y) ^ 2 := by nlinarith [sq_abs (f (x - y))]
      change K y * |f (x - y)| ≤ K y + K y * f (x - y) ^ 2
      nlinarith [hK_nn y]
    have hnn : 0 ≤ ∫ y, K y * (f (x - y) - c) ^ 2 ∂μ :=
      integral_nonneg fun y => mul_nonneg (hK_nn y) (sq_nonneg _)
    have hexp : (fun y => K y * (f (x - y) - c) ^ 2) =
        fun y => (K y * f (x - y) ^ 2 - 2 * c * (K y * f (x - y))) + c ^ 2 * K y := by
      ext y; ring
    have h1 : Integrable (fun y => K y * f (x - y) ^ 2 - 2 * c * (K y * f (x - y))) μ :=
      hfx2.sub (hKf.const_mul (2 * c))
    have h2 : Integrable (fun y => c ^ 2 * K y) μ := hKi.const_mul (c ^ 2)
    rw [hexp, integral_add h1 h2, integral_sub hfx2 (hKf.const_mul (2 * c)),
      integral_const_mul, integral_const_mul, hK_int] at hnn
    nlinarith
  have hae : ∀ᵐ x ∂μ, (∫ y, K (x - y) * f y ∂μ) ^ 2 ≤ ∫ y, K y * f (x - y) ^ 2 ∂μ :=
    hprod2.prod_right_ae.mono fun x hx => hpt x hx
  have hasm_conv : AEStronglyMeasurable (fun x => (∫ y, K (x - y) * f y ∂μ) ^ 2) μ := by
    have hmp_sub := measurePreserving_sub_prod μ μ
    have hasm_p : AEStronglyMeasurable (fun p : E × E => K p.2 * f (p.1 - p.2)) (μ.prod μ) :=
      (hK_cont.comp continuous_snd).aestronglyMeasurable.mul
        (hfm.comp_quasiMeasurePreserving
          ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν :=
            μ)).comp hmp_sub.quasiMeasurePreserving))
    have h1 : AEStronglyMeasurable (fun x => ∫ y, K y * f (x - y) ∂μ) μ :=
      hasm_p.integral_prod_right'
    exact (h1.pow 2).congr (Eventually.of_forall fun x => by
      change (∫ y, K y * f (x - y) ∂μ) ^ 2 = (∫ y, K (x - y) * f y ∂μ) ^ 2
      rw [conv_eq_swap μ K f x])
  have hint : Integrable (fun x => (∫ y, K (x - y) * f y ∂μ) ^ 2) μ :=
    hprod2.integral_prod_left.mono' hasm_conv
      (hae.mono fun x hx => (Real.norm_of_nonneg (sq_nonneg _)).trans_le hx)
  refine ⟨hint, ?_⟩
  calc (∫ x, (∫ y, K (x - y) * f y ∂μ) ^ 2 ∂μ)
      ≤ ∫ x, (∫ y, K y * f (x - y) ^ 2 ∂μ) ∂μ :=
        integral_mono_ae hint hprod2.integral_prod_left hae
    _ = ∫ y, (∫ x, K y * f (x - y) ^ 2 ∂μ) ∂μ := integral_integral_swap hprod2
    _ = ∫ x, f x ^ 2 ∂μ := by
        simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => f x ^ 2) _,
          integral_mul_const, hK_int, one_mul]

private lemma kernel_conv_l2_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : ℕ → E → ℝ} {r : ℕ → ℝ}
    (hr_tend : Tendsto r atTop (nhds 0))
    (hK_cont : ∀ n, Continuous (K n))
    (hK_supp : ∀ n, Function.support (K n) ⊆ ball 0 (r n))
    (hK_nn : ∀ n z, 0 ≤ K n z) (hK_int : ∀ n, ∫ z, K n z ∂μ = 1)
    {f : E → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n : ℕ => ∫ x, ((∫ y, K n (x - y) * f y ∂μ) - f x) ^ 2 ∂μ) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  obtain ⟨g, hg_cpt, hg_diff, hg_cont, hg_lp'⟩ :=
    hf'.exists_hasCompactSupport_integral_rpow_sub_le (show (0 : ℝ) < 2 by norm_num)
      (show 0 < ε / 12 by linarith)
  have hg_lp : MemLp g 2 μ := by simpa using hg_lp'
  obtain ⟨Rg, hRg⟩ := hg_cpt.isCompact.isBounded.subset_closedBall (0 : E)
  let B : Set E := closedBall 0 (Rg + 1)
  have hBfin : μ B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hBpos : 0 < (μ B).toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  let η0 : ℝ := Real.sqrt ((ε / 12) / ((μ B).toReal + 1))
  have hη0_pos : 0 < η0 := Real.sqrt_pos.mpr (div_pos (by linarith) hBpos)
  have huc := Metric.uniformContinuous_iff.mp (hg_cpt.uniformContinuous_of_continuous hg_cont)
  obtain ⟨δ0, hδ0, hδg⟩ := huc η0 hη0_pos
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    (hr_tend.eventually (gt_mem_nhds (lt_min hδ0 zero_lt_one)))
  refine ⟨N0, fun n hn => ?_⟩
  have hrn := hN0 n hn
  have hK_cpt : HasCompactSupport (K n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r n))
      ((hK_supp n).trans ball_subset_closedBall)
  have hfg_lp : MemLp (fun x => f x - g x) 2 μ := hf.sub hg_lp
  have hfg2 : Integrable (fun x => (f x - g x) ^ 2) μ :=
    (hfg_lp.integrable_mul hfg_lp).congr (Eventually.of_forall fun x => (sq (f x - g x)).symm)
  obtain ⟨hi_kfg2, hle_kfg2⟩ :=
    kernel_conv_l2_le μ (hK_cont n) hK_cpt (hK_nn n) (hK_int n) hfg2 hfg_lp.aestronglyMeasurable
  have hK_lp : MemLp (K n) 2 μ :=
    (hK_cont n).memLp_of_hasCompactSupport (μ := μ) hK_cpt
  have hKf : ∀ x, Integrable (fun y => K n (x - y) * f y) μ := fun x =>
    (hK_lp.comp_measurePreserving (by simpa only [Function.comp_def, sub_eq_add_neg] using
            (measurePreserving_add_left μ x).comp (Measure.measurePreserving_neg μ) :
            MeasurePreserving (fun y : E => x - y) μ μ)).integrable_mul hf
  have hKg : ∀ x, Integrable (fun y => K n (x - y) * g y) μ := fun x =>
    (hK_lp.comp_measurePreserving (by simpa only [Function.comp_def, sub_eq_add_neg] using
            (measurePreserving_add_left μ x).comp (Measure.measurePreserving_neg μ) :
            MeasurePreserving (fun y : E => x - y) μ μ)).integrable_mul hg_lp
  have hg_pt : ∀ x, ((∫ y, K n (x - y) * g y ∂μ) - g x) ^ 2 ≤
      B.indicator (fun _ => η0 ^ 2) x := by
    intro x
    have h1 := kernel_conv_cpt_unif μ ((hrn.trans_le (min_le_right _ _)).le) (hK_cont n)
      (hK_supp n) (hK_nn n) (hK_int n) hg_cont hg_cpt hRg
      (fun a b hab =>
        (Real.dist_eq (g a) (g b) ▸ (hδg (hab.trans (hrn.trans_le (min_le_left _ _)))).le))
      x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx] at h1 ⊢
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
    · rw [indicator_of_notMem hx] at h1 ⊢
      have h0 : (∫ y, K n (x - y) * g y ∂μ) - g x = 0 :=
        abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
      simp [h0]
  have hi_ind : Integrable (B.indicator (fun _ => η0 ^ 2)) μ :=
    (integrableOn_const hBfin).integrable_indicator measurableSet_closedBall
  have htot : (∫ x, ((∫ y, K n (x - y) * f y ∂μ) - f x) ^ 2 ∂μ) ≤
      3 * ((∫ x, (∫ y, K n (x - y) * (f y - g y) ∂μ) ^ 2 ∂μ) +
        (∫ x, B.indicator (fun _ => η0 ^ 2) x ∂μ) + ∫ x, (f x - g x) ^ 2 ∂μ) := by
    have hi12 : Integrable (fun x => (∫ y, K n (x - y) * (f y - g y) ∂μ) ^ 2 +
        B.indicator (fun _ => η0 ^ 2) x) μ := hi_kfg2.add hi_ind
    have hi123 : Integrable (fun x => ((∫ y, K n (x - y) * (f y - g y) ∂μ) ^ 2 +
        B.indicator (fun _ => η0 ^ 2) x) + (f x - g x) ^ 2) μ := hi12.add hfg2
    rw [← integral_add hi_kfg2 hi_ind, ← integral_add hi12 hfg2, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (hi123.const_mul 3) (Eventually.of_forall fun x => ?_)
    have hsp : (∫ y, K n (x - y) * f y ∂μ) - f x =
        (∫ y, K n (x - y) * (f y - g y) ∂μ) +
          ((∫ y, K n (x - y) * g y ∂μ) - g x) - (f x - g x) := by
      simp_rw [mul_sub]
      rw [integral_sub (hKf x) (hKg x)]
      ring
    dsimp only; rw [hsp]
    have hsq : ∀ a b c : ℝ, (a + b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
    exact (hsq _ _ _).trans (by nlinarith [hg_pt x])
  have hfg2_le : (∫ x, (f x - g x) ^ 2 ∂μ) ≤ ε / 12 := by
    refine (le_of_eq ?_).trans hg_diff
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hind2_le : (∫ x, B.indicator (fun _ => η0 ^ 2) x ∂μ) ≤ ε / 12 := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real,
      Real.sq_sqrt (div_pos (by linarith) hBpos).le]
    have h1 : (μ B).toReal / ((μ B).toReal + 1) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) hBpos.le
    calc (μ B).toReal * ((ε / 12) / ((μ B).toReal + 1))
        = (ε / 12) * ((μ B).toReal / ((μ B).toReal + 1)) := by ring
      _ ≤ (ε / 12) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ε / 12 := mul_one _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith

-- Section 4: Mollifier kernels and jointly measurable weak gradient

private noncomputable def molTX (d : ℕ) (δ : ℝ) (p : ℝ × Euc d) : ℝ :=
  molT δ p.1 * molX d δ p.2

private lemma molX_props (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (molX d δ) ∧
      (∀ z, 0 ≤ molX d δ z) ∧
      Function.support (molX d δ) = ball 0 δ ∧
      HasCompactSupport (molX d δ) ∧
      (∫ z, molX d δ z) = 1 :=
  ⟨(bumpOf (E := Euc d) δ).contDiff_normed,
    fun _ => (bumpOf (E := Euc d) δ).nonneg_normed _,
    (bumpOf (E := Euc d) δ).support_normed_eq.trans (by rw [bumpOf_rOut hδ]),
    (bumpOf (E := Euc d) δ).hasCompactSupport_normed,
    (bumpOf (E := Euc d) δ).integral_normed⟩

private lemma molT_props {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (molT δ) ∧
      (∀ r, 0 ≤ molT δ r) ∧
      Function.support (molT δ) = ball 0 δ ∧
      HasCompactSupport (molT δ) ∧
      (∫ r, molT δ r) = 1 :=
  ⟨(bumpOf (E := ℝ) δ).contDiff_normed,
    fun _ => (bumpOf (E := ℝ) δ).nonneg_normed _,
    (bumpOf (E := ℝ) δ).support_normed_eq.trans (by rw [bumpOf_rOut hδ]),
    (bumpOf (E := ℝ) δ).hasCompactSupport_normed,
    (bumpOf (E := ℝ) δ).integral_normed⟩

private lemma molTX_props (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (molTX d δ) ∧
      (∀ p, 0 ≤ molTX d δ p) ∧
      Function.support (molTX d δ) ⊆ ball 0 δ ∧
      HasCompactSupport (molTX d δ) ∧
      (∫ p, molTX d δ p) = 1 := by
  obtain ⟨ht_cd, ht_nn, ht_sp, _, ht_int⟩ := molT_props hδ
  obtain ⟨hx_cd, hx_nn, hx_sp, _, hx_int⟩ := molX_props d hδ
  have hsp : Function.support (molTX d δ) ⊆ ball 0 δ := by
    intro p hp
    simp only [molTX, Function.mem_support, mul_ne_zero_iff] at hp
    have h1 : ‖p.1‖ < δ := mem_ball_zero_iff.mp (ht_sp ▸ Function.mem_support.mpr hp.1)
    have h2 : ‖p.2‖ < δ := mem_ball_zero_iff.mp (hx_sp ▸ Function.mem_support.mpr hp.2)
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt h1 h2
  refine ⟨(ht_cd.comp contDiff_fst).mul (hx_cd.comp contDiff_snd),
    fun p => mul_nonneg (ht_nn p.1) (hx_nn p.2), hsp,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
      (hsp.trans ball_subset_closedBall), ?_⟩
  change (∫ p : ℝ × Euc d, molT δ p.1 * molX d δ p.2) = 1
  rw [Measure.volume_eq_prod, integral_prod_mul, ht_int, hx_int, one_mul]

private lemma restrict_slab (d : ℕ) (S : Set ℝ) :
    (volume : Measure (ℝ × Euc d)).restrict (S ×ˢ (univ : Set (Euc d))) =
      (volume.restrict S).prod (volume : Measure (Euc d)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma rho_slab_integrable {d : ℕ} {ρ : ℝ → Euc d → ℝ}
    (hρ_pos : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hρ_int : ∀ s ≥ 0, Integrable (ρ s) ∧ ∫ x, ρ s x = 1)
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Ici 0 ×ˢ univ))
    {T : ℝ} :
    IntegrableOn (Function.uncurry ρ) (Ioc 0 T ×ˢ (univ : Set (Euc d))) := by
  have hasm : AEStronglyMeasurable (Function.uncurry ρ)
      (volume.restrict (Ioc 0 T ×ˢ (univ : Set (Euc d)))) :=
    (hρ_cont.mono (fun _ hp => ⟨hp.1.1.le, trivial⟩)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  unfold IntegrableOn; rw [restrict_slab] at hasm ⊢
  refine (integrable_prod_iff hasm).mpr ?_
  have hae_pos : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), 0 ≤ s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => hs.1.le
  refine ⟨hae_pos.mono fun s hs => (hρ_int s hs).1, ?_⟩
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).congr_fun
    (fun s hs => ?_) measurableSet_Ioc
  have h1 : (∫ x, ‖ρ s x‖) = ∫ x, ρ s x :=
    integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (hρ_pos s hs.1.le x).le)
  exact (h1.trans (hρ_int s hs.1.le).2).symm

private lemma fderiv_molX_sub_apply {d : ℕ} (δ : ℝ) (x y : Euc d) (v : Euc d) :
    fderiv ℝ (fun z => molX d δ (x - z)) y v = -fderiv ℝ (molX d δ) (x - y) v := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (molX d δ) := (bumpOf (E := Euc d) δ).contDiff_normed
  have h1 : HasFDerivAt (molX d δ) (fderiv ℝ (molX d δ) (x - y)) (x - y) :=
    (hcd.differentiable top_enat_ne_zero).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun z : Euc d => x - z) (-ContinuousLinearMap.id ℝ (Euc d)) y :=
    (hasFDerivAt_id y).const_sub x
  have h12 : HasFDerivAt (fun z : Euc d => molX d δ (x - z))
      ((fderiv ℝ (molX d δ) (x - y)).comp (-ContinuousLinearMap.id ℝ (Euc d))) y := h1.comp y h2
  rw [h12.fderiv]
  simp

private lemma weakGrad_molX_conv {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hw : OMA.S_mo_396520.IsWeakGrad u g) {δ : ℝ} (hδ : 0 < δ) (i : Fin d) (x : Euc d) :
    (∫ y, u y * fderiv ℝ (molX d δ) (x - y) (EuclideanSpace.single i 1)) =
      ∫ y, molX d δ (x - y) * g y i := by
  obtain ⟨hcd, _, _, hcpt, _⟩ := molX_props d hδ
  let ψ : Euc d → ℝ := fun y => molX d δ (x - y)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hcd.comp (contDiff_const.sub contDiff_id)
  obtain ⟨R0, hR0⟩ := hcpt.isCompact.isBounded.subset_closedBall (0 : Euc d)
  have hψ_cpt : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R0) ?_
    intro y hy
    have hm : x - y ∈ tsupport (molX d δ) := subset_tsupport _ hy
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact mem_closedBall_zero_iff.mp (hR0 hm)
  have hibp := hw.2.2 ψ hψ_cd hψ_cpt i
  have hlhs : (∫ y, u y * fderiv ℝ ψ y (EuclideanSpace.single i 1)) =
      -∫ y, u y * fderiv ℝ (molX d δ) (x - y) (EuclideanSpace.single i 1) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [ψ]
    rw [fderiv_molX_sub_apply, mul_neg]
  rw [hlhs, neg_inj] at hibp
  exact hibp.trans (integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _))

private lemma exists_measurable_weakGrad {d : ℕ} {ρ : ℝ → Euc d → ℝ}
    {gradRho : ℝ → Euc d → Euc d} {T : ℝ} (hT : 0 < T)
    (hρ_pos : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hρ_int : ∀ s ≥ 0, Integrable (ρ s) ∧ ∫ x, ρ s x = 1)
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Ici 0 ×ˢ univ))
    (hweak : ∀ᵐ s ∂(volume.restrict (Ioi 0)), OMA.S_mo_396520.IsWeakGrad (ρ s) (gradRho s))
    (hfisher : IntegrableOn
      (fun p : ℝ × Euc d => ‖gradRho p.1 p.2‖ ^ 2 / ρ p.1 p.2) (Ioc 0 T ×ˢ univ)) :
    ∃ G : ℝ → Euc d → Euc d,
      AEStronglyMeasurable (Function.uncurry G)
        (volume.restrict (Ioc 0 T ×ˢ (univ : Set (Euc d)))) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
        (∀ᵐ x, G s x = gradRho s x) ∧ OMA.S_mo_396520.IsWeakGrad (ρ s) (G s)) ∧
      IntegrableOn (fun p : ℝ × Euc d => ‖G p.1 p.2‖ ^ 2 / ρ p.1 p.2)
        (Ioc 0 T ×ˢ (univ : Set (Euc d))) := by
  let _ := hT
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  let QT : Set (ℝ × Euc d) := Ioc 0 T ×ˢ univ
  let δk : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hδk_pos : ∀ k, 0 < δk k := fun k => inv_pos.mpr (by positivity)
  have hδk_tend : Tendsto δk atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let gk : ℕ → Fin d → ℝ → Euc d → ℝ := fun k i s x =>
    ∫ y, ρ s y * fderiv ℝ (molX d (δk k)) (x - y) (EuclideanSpace.single i 1)
  have hgk_asm : ∀ k i, AEStronglyMeasurable (fun p : ℝ × Euc d => gk k i p.1 p.2)
      (μT.prod volume) := by
    intro k i
    have hφ_cont : Continuous (fun z =>
        fderiv ℝ (molX d (δk k)) z (EuclideanSpace.single i 1)) :=
      (((molX_props d (hδk_pos k)).1.continuous_fderiv top_enat_ne_zero).clm_apply continuous_const)
    have hprod_cont : ContinuousOn
        (fun q : (ℝ × Euc d) × Euc d =>
          ρ q.1.1 q.2 * fderiv ℝ (molX d (δk k)) (q.1.2 - q.2) (EuclideanSpace.single i 1))
        (QT ×ˢ (univ : Set (Euc d))) := by
      refine (hρ_cont.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn ?_).mul
        (hφ_cont.comp (continuous_fst.snd.sub continuous_snd)).continuousOn
      intro q hq
      exact ⟨hq.1.1.1.le, trivial⟩
    have hasm : AEStronglyMeasurable
        (fun q : (ℝ × Euc d) × Euc d =>
          ρ q.1.1 q.2 * fderiv ℝ (molX d (δk k)) (q.1.2 - q.2) (EuclideanSpace.single i 1))
        ((μT.prod (volume : Measure (Euc d))).prod (volume : Measure (Euc d))) := by
      have h1 : AEStronglyMeasurable
          (fun q : (ℝ × Euc d) × Euc d =>
            ρ q.1.1 q.2 * fderiv ℝ (molX d (δk k)) (q.1.2 - q.2) (EuclideanSpace.single i 1))
          (volume.restrict (QT ×ˢ (univ : Set (Euc d)))) :=
        hprod_cont.aestronglyMeasurable
          ((measurableSet_Ioc.prod MeasurableSet.univ).prod MeasurableSet.univ)
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        restrict_slab] at h1
    exact hasm.integral_prod_right'
  have hρ_QT := rho_slab_integrable hρ_pos hρ_int hρ_cont (T := T)
  have hF_int : Integrable (fun p : ℝ × Euc d => ‖gradRho p.1 p.2‖ ^ 2 / ρ p.1 p.2 + ρ p.1 p.2)
      (μT.prod volume) := by
    rw [← restrict_slab]
    exact hfisher.add hρ_QT
  let Bfn : ℝ → ℝ := fun s => ∫ x, (‖gradRho s x‖ ^ 2 / ρ s x + ρ s x)
  have hB_int : Integrable Bfn μT := hF_int.integral_prod_left
  have hweak_T : ∀ᵐ s ∂μT, OMA.S_mo_396520.IsWeakGrad (ρ s) (gradRho s) :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hweak
  have hgood : ∀ᵐ s ∂μT, s ∈ Ioc 0 T ∧ OMA.S_mo_396520.IsWeakGrad (ρ s) (gradRho s) ∧
      Integrable (fun x => ‖gradRho s x‖ ^ 2 / ρ s x + ρ s x) :=
    (ae_restrict_mem measurableSet_Ioc).and (hweak_T.and hF_int.prod_right_ae)
  have hcoord : ∀ i : Fin d, ∃ Gi : ℝ × Euc d → ℝ,
      AEStronglyMeasurable Gi (μT.prod volume) ∧
      ∀ᵐ s ∂μT, ∀ᵐ x, Gi (s, x) = gradRho s x i := by
    intro i
    let Cjk : ℕ → ℕ → ℝ → ℝ := fun j k s => ∫ x, |gk j i s x - gk k i s x|
    let cE : ℕ → ℕ → ℝ → ENNReal := fun j k s => ENNReal.ofReal (Cjk j k s)
    let eE : ℕ → ℝ → ENNReal := fun N s => ⨆ j ≥ N, ⨆ k ≥ N, cE j k s
    have hCjk_asm : ∀ j k, AEStronglyMeasurable (Cjk j k) μT := fun j k =>
      (((hgk_asm j i).sub (hgk_asm k i)).norm.congr
        (Eventually.of_forall fun _ => Real.norm_eq_abs _)).integral_prod_right'
    have heE_m : ∀ N, AEMeasurable (eE N) μT := fun N =>
      AEMeasurable.biSup {j : ℕ | j ≥ N} (Set.to_countable _) fun j _ =>
        AEMeasurable.biSup {k : ℕ | k ≥ N} (Set.to_countable _) fun k _ =>
          (hCjk_asm j k).aemeasurable.ennreal_ofReal
    let Dk : ℕ → ℝ → ℝ := fun k s => ∫ x, |gk k i s x - gradRho s x i|
    have hgood_i : ∀ᵐ s ∂μT,
        (∀ k, Integrable (fun x => gk k i s x) ∧ Dk k s ≤ Bfn s) ∧
        Tendsto (fun k => Dk k s) atTop (nhds 0) ∧
        (∀ j k, Cjk j k s ≤ Dk j s + Dk k s) ∧
        (∀ N, eE N s ≤ ENNReal.ofReal (2 * Bfn s)) ∧
        Tendsto (fun N => eE N s) atTop (nhds 0) := by
      refine hgood.mono fun s ⟨hs, hws, hFs⟩ => ?_
      have hgi : Integrable (fun x => gradRho s x i) :=
        (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp hws.2.1
      have hconv_eq : ∀ k x,
          gk k i s x = ∫ y, molX d (δk k) (x - y) * gradRho s y i :=
        fun k x => weakGrad_molX_conv hws (hδk_pos k) i x
      have hgle_B : 2 * (∫ x, |gradRho s x i|) ≤ Bfn s := by
        rw [← integral_const_mul]
        refine integral_mono (hgi.abs.const_mul 2) hFs fun x => ?_
        dsimp only
        have hrp : 0 < ρ s x := hρ_pos s hs.1.le x
        have h1 : |gradRho s x i| ≤ ‖gradRho s x‖ := by
          have hsq : (gradRho s x i) ^ 2 ≤ ‖gradRho s x‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            simpa [Real.norm_eq_abs, sq_abs] using
              Finset.single_le_sum (f := fun j => ‖gradRho s x j‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
        have h2 : 2 * ‖gradRho s x‖ ≤ ‖gradRho s x‖ ^ 2 / ρ s x + ρ s x := by
          rw [← sub_le_iff_le_add, le_div_iff₀ hrp]
          nlinarith [sq_nonneg (‖gradRho s x‖ - ρ s x)]
        linarith
      have hDk_bd : ∀ k, Integrable (fun x => gk k i s x) ∧ Dk k s ≤ Bfn s := by
        intro k
        obtain ⟨hcd, hnn, _, hcpt, hint1⟩ := molX_props d (hδk_pos k)
        obtain ⟨hki, hkle⟩ := kernel_conv_l1_le volume hcd.continuous hcpt hnn hint1 hgi
        have hki' : Integrable (fun x => gk k i s x) :=
          hki.congr (Eventually.of_forall fun x => (hconv_eq k x).symm)
        have hle : Dk k s ≤ (∫ x, |gk k i s x|) + ∫ x, |gradRho s x i| := by
          rw [← integral_add hki'.abs hgi.abs]
          exact integral_mono (hki'.sub hgi).abs (hki'.abs.add hgi.abs) fun x =>
            abs_sub _ _
        have hkle' : (∫ x, |gk k i s x|) ≤ ∫ x, |gradRho s x i| := by
          simpa only [hconv_eq k] using hkle
        exact ⟨hki', by linarith⟩
      have hDk_tend : Tendsto (fun k => Dk k s) atTop (nhds 0) := by
        have ht := kernel_conv_l1_tendsto volume hδk_pos hδk_tend
          (fun k => (molX_props d (hδk_pos k)).1.continuous)
          (fun k => (molX_props d (hδk_pos k)).2.2.1.subset)
          (fun k => (molX_props d (hδk_pos k)).2.1)
          (fun k => (molX_props d (hδk_pos k)).2.2.2.2) hgi
        simpa only [Dk, hconv_eq] using ht
      have hC_le : ∀ j k, Cjk j k s ≤ Dk j s + Dk k s := by
        intro j k
        have hd1 : Integrable (fun x => |gk j i s x - gradRho s x i|) :=
          ((hDk_bd j).1.sub hgi).abs
        have hd2 : Integrable (fun x => |gk k i s x - gradRho s x i|) :=
          ((hDk_bd k).1.sub hgi).abs
        rw [← integral_add hd1 hd2]
        refine integral_mono ((hDk_bd j).1.sub (hDk_bd k).1).abs (hd1.add hd2) fun x => ?_
        dsimp only
        have hsp : gk j i s x - gk k i s x =
            (gk j i s x - gradRho s x i) - (gk k i s x - gradRho s x i) := by ring
        rw [hsp]
        exact abs_sub _ _
      have he_le : ∀ N, eE N s ≤ ENNReal.ofReal (2 * Bfn s) := fun N =>
        iSup₂_le fun j _ => iSup₂_le fun k _ => ENNReal.ofReal_le_ofReal
          ((hC_le j k).trans (by linarith [(hDk_bd j).2, (hDk_bd k).2]))
      have he_tend : Tendsto (fun N => eE N s) atTop (nhds 0) := by
        refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
        by_cases htop : η = ⊤
        · exact ⟨0, fun _ _ => htop ▸ le_top⟩
        · have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
          obtain ⟨N0, hN0⟩ := eventually_atTop.mp
            (hDk_tend.eventually (gt_mem_nhds (half_pos hηr)))
          refine ⟨N0, fun N hN => ?_⟩
          rw [← ENNReal.ofReal_toReal htop]
          exact iSup₂_le fun j hj => iSup₂_le fun k hk => ENNReal.ofReal_le_ofReal
            ((hC_le j k).trans (by linarith [hN0 j (hN.trans hj), hN0 k (hN.trans hk)]))
      exact ⟨hDk_bd, hDk_tend, hC_le, he_le, he_tend⟩
    have hdom_fin : (∫⁻ s, ENNReal.ofReal (2 * Bfn s) ∂μT) ≠ ⊤ :=
      ne_top_of_le_ne_top (hB_int.const_mul 2).hasFiniteIntegral.ne
        (lintegral_mono fun s => Real.ofReal_le_enorm (2 * Bfn s))
    have he_int_tend : Tendsto (fun N => ∫⁻ s, eE N s ∂μT) atTop (nhds 0) := by
      have h := tendsto_lintegral_of_dominated_convergence' (fun s => ENNReal.ofReal (2 * Bfn s))
        heE_m (fun N => hgood_i.mono fun s hs => hs.2.2.2.1 N) hdom_fin
        (hgood_i.mono fun s hs => hs.2.2.2.2)
      simpa using h
    have hexN : ∀ m : ℕ, ∃ N : ℕ, (∫⁻ s, eE N s ∂μT) ≤ ((1 : ENNReal) / 2) ^ m := by
      intro m
      have hpos : (0 : ENNReal) < ((1 : ENNReal) / 2) ^ m :=
        ENNReal.pow_pos (by norm_num) m
      obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp he_int_tend) _ hpos
      exact ⟨N, hN N le_rfl⟩
    let chooseN : ℕ → ℕ := fun m => Classical.choose (hexN m)
    have hchooseN : ∀ m, (∫⁻ s, eE (chooseN m) s ∂μT) ≤ ((1 : ENNReal) / 2) ^ m :=
      fun m => Classical.choose_spec (hexN m)
    let km : ℕ → ℕ :=
      fun m => Nat.rec (chooseN 0) (fun r prev => max (prev + 1) (chooseN (r + 1))) m
    have hkm_ge : ∀ m, chooseN m ≤ km m := by
      intro m; cases m with
      | zero => exact le_rfl
      | succ r => exact le_max_right _ _
    have hkm_step : ∀ m, km m + 1 ≤ km (m + 1) := fun _ => le_max_left _ _
    have hkm_mono : StrictMono km := strictMono_nat_of_lt_succ fun m => hkm_step m
    have hdiff_le : ∀ m,
        (∫⁻ p, ‖gk (km (m + 1)) i p.1 p.2 - gk (km m) i p.1 p.2‖ₑ ∂(μT.prod volume)) ≤
          ((1 : ENNReal) / 2) ^ m := by
      intro m
      have hdm : AEMeasurable
          (fun p : ℝ × Euc d => ‖gk (km (m + 1)) i p.1 p.2 - gk (km m) i p.1 p.2‖ₑ)
          (μT.prod volume) :=
        ((hgk_asm (km (m + 1)) i).sub (hgk_asm (km m) i)).enorm
      rw [lintegral_prod _ hdm]
      refine (lintegral_mono_ae (hgood_i.mono fun s hs => ?_)).trans (hchooseN m)
      have hfi : Integrable (fun x => |gk (km m) i s x - gk (km (m + 1)) i s x|) :=
        ((hs.1 (km m)).1.sub (hs.1 (km (m + 1))).1).abs
      have heq : (∫⁻ x, ‖gk (km (m + 1)) i s x - gk (km m) i s x‖ₑ) =
          cE (km m) (km (m + 1)) s := by
        dsimp only [cE, Cjk]
        rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun _ => abs_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [abs_sub_comm, ← Real.norm_eq_abs, ofReal_norm]
      rw [heq]
      have h1 : chooseN m ≤ km m := hkm_ge m
      have h2 : chooseN m ≤ km (m + 1) := h1.trans ((Nat.le_succ _).trans (hkm_step m))
      exact le_iSup₂_of_le (km m) h1 (le_iSup₂_of_le (km (m + 1)) h2 le_rfl)
    have htsum_lt : (∫⁻ p, (∑' m, ‖gk (km (m + 1)) i p.1 p.2 - gk (km m) i p.1 p.2‖ₑ)
        ∂(μT.prod volume)) < ⊤ := by
      have hterm_m : ∀ m, AEMeasurable (fun p : ℝ × Euc d =>
        ‖gk (km (m + 1)) i p.1 p.2 - gk (km m) i p.1 p.2‖ₑ) (μT.prod volume) :=
        fun m => ((hgk_asm (km (m + 1)) i).sub (hgk_asm (km m) i)).enorm
      rw [lintegral_tsum hterm_m]
      refine (ENNReal.tsum_le_tsum hdiff_le).trans_lt ?_
      rw [ENNReal.tsum_geometric]
      norm_num
    have hsum_m : AEMeasurable
        (fun p : ℝ × Euc d => ∑' m, ‖gk (km (m + 1)) i p.1 p.2 - gk (km m) i p.1 p.2‖ₑ)
        (μT.prod volume) := by
      simp_rw [ENNReal.tsum_eq_iSup_sum]
      exact AEMeasurable.iSup fun F => Finset.aemeasurable_fun_sum F fun m _ =>
        ((hgk_asm (km (m + 1)) i).sub (hgk_asm (km m) i)).enorm
    have hae_fin : ∀ᵐ p ∂(μT.prod volume),
        (∑' m, ‖gk (km (m + 1)) i p.1 p.2 - gk (km m) i p.1 p.2‖ₑ) < ⊤ :=
      ae_lt_top' hsum_m htsum_lt.ne
    let Gi : ℝ × Euc d → ℝ := fun p => limUnder atTop (fun m => gk (km m) i p.1 p.2)
    have hae_conv : ∀ᵐ p ∂(μT.prod volume),
        Tendsto (fun m => gk (km m) i p.1 p.2) atTop (nhds (Gi p)) := by
      refine hae_fin.mono fun p hp => ?_
      have hsum : Summable (fun m => dist (gk (km m) i p.1 p.2) (gk (km (m + 1)) i p.1 p.2)) := by
        have hne : (∑' m, ‖gk (km (m + 1)) i p.1 p.2 - gk (km m) i p.1 p.2‖ₑ) ≠ ⊤ := hp.ne
        have hnn : Summable (fun m => ‖gk (km (m + 1)) i p.1 p.2 - gk (km m) i p.1 p.2‖₊) :=
          ENNReal.tsum_coe_ne_top_iff_summable.mp hne
        refine (NNReal.summable_coe.mpr hnn).congr fun m => ?_
        rw [coe_nnnorm, dist_comm, dist_eq_norm]
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
      rwa [show Gi p = l from hl.limUnder_eq]
    have hGi_asm : AEStronglyMeasurable Gi (μT.prod volume) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun m => hgk_asm (km m) i) hae_conv
    have hae_slice : ∀ᵐ s ∂μT, ∀ᵐ x,
        Tendsto (fun m => gk (km m) i s x) atTop (nhds (Gi (s, x))) :=
      Measure.ae_ae_of_ae_prod hae_conv
    refine ⟨Gi, hGi_asm, (hae_slice.and (hgood_i.and hgood)).mono fun s ⟨hconv_s, hgi_s, hgs⟩ => ?_⟩
    have hgi : Integrable (fun x => gradRho s x i) :=
      (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp hgs.2.1.2.1
    have hlinf : (∫⁻ x, ‖Gi (s, x) - gradRho s x i‖ₑ) = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      have hsub_t : Tendsto (fun m => ENNReal.ofReal (Dk (km m) s)) atTop (nhds 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp (hgi_s.2.1.comp hkm_mono.tendsto_atTop)
      have heq_m : ∀ m, (∫⁻ x, ‖gk (km m) i s x - gradRho s x i‖ₑ) =
          ENNReal.ofReal (Dk (km m) s) := by
        intro m
        have hfi : Integrable (fun x => |gk (km m) i s x - gradRho s x i|) :=
          ((hgi_s.1 (km m)).1.sub hgi).abs
        dsimp only [Dk]
        rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun _ => abs_nonneg _)]
        exact lintegral_congr fun x => by rw [← Real.norm_eq_abs, ofReal_norm]
      calc (∫⁻ x, ‖Gi (s, x) - gradRho s x i‖ₑ)
          = ∫⁻ x, liminf (fun m => ‖gk (km m) i s x - gradRho s x i‖ₑ) atTop := by
            refine lintegral_congr_ae (hconv_s.mono fun x hx => ?_)
            exact (((hx.sub_const _).enorm).liminf_eq).symm
        _ ≤ liminf (fun m => ∫⁻ x, ‖gk (km m) i s x - gradRho s x i‖ₑ) atTop :=
            lintegral_liminf_le' fun m => ((hgi_s.1 (km m)).1.sub hgi).aestronglyMeasurable.enorm
        _ = 0 := by simp_rw [heq_m]; exact hsub_t.liminf_eq
    have hGis_asm : AEStronglyMeasurable (fun x => Gi (s, x)) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun m => (hgi_s.1 (km m)).1.aestronglyMeasurable) hconv_s
    have hae0 : ∀ᵐ x, ‖Gi (s, x) - gradRho s x i‖ₑ = 0 :=
      (lintegral_eq_zero_iff' (hGis_asm.sub hgi.aestronglyMeasurable).enorm).mp hlinf
    exact hae0.mono fun x hx => sub_eq_zero.mp (enorm_eq_zero.mp hx)
  choose Gi hGi_asm hGi_ae using hcoord
  let G : ℝ → Euc d → Euc d := fun s x =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => Gi i (s, x))
  have hG_asm : AEStronglyMeasurable (Function.uncurry G) (volume.restrict QT) := by
    rw [restrict_slab]
    have hsum : AEStronglyMeasurable
        (fun p : ℝ × Euc d => ∑ i : Fin d, Gi i p • (EuclideanSpace.single i 1 : Euc d))
        (μT.prod volume) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        (hGi_asm i).smul_const (EuclideanSpace.single i 1)
    refine hsum.congr (Eventually.of_forall fun p => ?_)
    ext j
    simp [G, Pi.single_apply, Function.uncurry]
  have hall_i : ∀ᵐ s ∂μT, ∀ i : Fin d, ∀ᵐ x, Gi i (s, x) = gradRho s x i :=
    ae_all_iff.mpr hGi_ae
  have hG_ae : ∀ᵐ s ∂μT, (∀ᵐ x, G s x = gradRho s x) ∧ OMA.S_mo_396520.IsWeakGrad (ρ s) (G s) := by
    refine (hall_i.and hweak_T).mono fun s ⟨hsi, hws⟩ => ?_
    have hxeq : ∀ᵐ x, G s x = gradRho s x :=
      (ae_all_iff.mpr hsi).mono fun x hx => by ext i; exact hx i
    refine ⟨hxeq, hws.1, hws.2.1.congr (EventuallyEq.symm hxeq), fun ψ hψ hψc i => ?_⟩
    rw [hws.2.2 ψ hψ hψc i, neg_inj]
    exact integral_congr_ae (hxeq.mono fun x hx => by dsimp only; rw [hx])
  have hG_fish : IntegrableOn (fun p : ℝ × Euc d => ‖G p.1 p.2‖ ^ 2 / ρ p.1 p.2) QT := by
    have hρ_asm : AEStronglyMeasurable (Function.uncurry ρ) (volume.restrict QT) :=
      hρ_QT.aestronglyMeasurable
    have hasm : AEStronglyMeasurable
        (fun p : ℝ × Euc d => ‖G p.1 p.2‖ ^ 2 / ρ p.1 p.2) (volume.restrict QT) := by
      simp_rw [div_eq_mul_inv]; exact (hG_asm.norm.pow 2).mul (real_asm_inv hρ_asm)
    unfold IntegrableOn at hfisher ⊢; rw [restrict_slab] at hasm hfisher ⊢
    refine (integrable_prod_iff hasm).mpr ?_
    refine ⟨(hG_ae.and hfisher.prod_right_ae).mono fun s ⟨hseq, hfs⟩ =>
      hfs.congr (hseq.1.mono fun x hx => by dsimp only; rw [hx]), ?_⟩
    refine hfisher.integral_prod_left.congr ((hG_ae.and (ae_restrict_mem measurableSet_Ioc)).mono
      fun s ⟨hseq, hs⟩ => integral_congr_ae (hseq.1.mono fun x hx => ?_))
    change ‖gradRho s x‖ ^ 2 / ρ s x = ‖‖G s x‖ ^ 2 / ρ s x‖
    rw [hx, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hρ_pos s hs.1.le x).le)]
  exact ⟨G, hG_asm, hG_ae, hG_fish⟩

private lemma euc_coord_abs_le {d : ℕ} (v : Euc d) (i : Fin d) : |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))

private noncomputable def fluxVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Euc d → Euc d) (ρ : ℝ → Euc d → ℝ) (G : ℝ → Euc d → Euc d)
    (s : ℝ) (x : Euc d) : Euc d :=
  Matrix.toEuclideanLin A (G s x) + ρ s x • b x

private lemma inner_flux_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Euc d → Euc d)
    (ρ : ℝ → Euc d → ℝ) (G : ℝ → Euc d → Euc d) {s : ℝ} {x : Euc d}
    (hrp : 0 < ρ s x) (v : Euc d) :
    inner ℝ (Matrix.toEuclideanLin A (OMA.S_mo_396520.gradLog (ρ s) (G s) x) + b x) v * ρ s x =
      inner ℝ (fluxVec A b ρ G s x) v := by
  have hvec : ρ s x • (Matrix.toEuclideanLin A (OMA.S_mo_396520.gradLog (ρ s) (G s) x) + b x) =
      fluxVec A b ρ G s x := by
    simp only [OMA.S_mo_396520.gradLog, fluxVec, map_smul, smul_add, smul_smul,
      mul_inv_cancel₀ hrp.ne', one_smul]
  rw [← hvec, real_inner_smul_left]
  ring

private lemma slab_flux_diss_integrable {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {b : Euc d → Euc d} (hb_cont : Continuous b)
    {R : Euc d → ℝ} (hR : ContDiff ℝ (⊤ : ℕ∞) R) (hR_pos : ∀ x, 0 < R x)
    {ρ : ℝ → Euc d → ℝ} {G : ℝ → Euc d → Euc d} {T : ℝ}
    (hρ_pos : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hρ_QT : IntegrableOn (Function.uncurry ρ) (Ioc 0 T ×ˢ univ))
    (hG_asm : AEStronglyMeasurable (Function.uncurry G) (volume.restrict (Ioc 0 T ×ˢ univ)))
    (hG_fish : IntegrableOn (fun p : ℝ × Euc d => ‖G p.1 p.2‖ ^ 2 / ρ p.1 p.2) (Ioc 0 T ×ˢ univ))
    (hb_l2 : IntegrableOn (fun p : ℝ × Euc d => ‖b p.2‖ ^ 2 * ρ p.1 p.2) (Ioc 0 T ×ˢ univ))
    (hR_l2 : IntegrableOn
      (fun p : ℝ × Euc d => ‖gradient (fun y => Real.log (R y)) p.2‖ ^ 2 * ρ p.1 p.2)
      (Ioc 0 T ×ˢ univ)) :
    IntegrableOn (Function.uncurry G) (Ioc 0 T ×ˢ univ) ∧
      IntegrableOn (Function.uncurry (fluxVec A b ρ G)) (Ioc 0 T ×ˢ univ) ∧
      IntegrableOn
        (fun p : ℝ × Euc d => ‖fluxVec A b ρ G p.1 p.2‖ ^ 2 / ρ p.1 p.2) (Ioc 0 T ×ˢ univ) ∧
      IntegrableOn
        (fun p : ℝ × Euc d => ‖fluxVec A b ρ G p.1 p.2‖ *
          (‖G p.1 p.2‖ / ρ p.1 p.2 + ‖gradient (fun y => Real.log (R y)) p.2‖))
        (Ioc 0 T ×ˢ univ) := by
  let QT : Set (ℝ × Euc d) := Ioc 0 T ×ˢ univ
  have hmQT : MeasurableSet QT := measurableSet_Ioc.prod MeasurableSet.univ
  let Aclm : Euc d →L[ℝ] Euc d := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hG_int : IntegrableOn (Function.uncurry G) QT := by
    refine (hG_fish.add hρ_QT).mono' hG_asm ((ae_restrict_mem hmQT).mono fun p hp => ?_)
    have hrp : 0 < ρ p.1 p.2 := hρ_pos p.1 hp.1.1.le p.2
    change ‖G p.1 p.2‖ ≤ ‖G p.1 p.2‖ ^ 2 / ρ p.1 p.2 + ρ p.1 p.2
    rw [← sub_le_iff_le_add, le_div_iff₀ hrp]
    nlinarith [sq_nonneg (‖G p.1 p.2‖ - ρ p.1 p.2), norm_nonneg (G p.1 p.2)]
  have hρb_asm : AEStronglyMeasurable (fun p : ℝ × Euc d => ρ p.1 p.2 • b p.2)
      (volume.restrict QT) :=
    hρ_QT.aestronglyMeasurable.smul (hb_cont.comp continuous_snd).aestronglyMeasurable
  have hρb_int : IntegrableOn (fun p : ℝ × Euc d => ρ p.1 p.2 • b p.2) QT := by
    refine (hb_l2.add hρ_QT).mono' hρb_asm ((ae_restrict_mem hmQT).mono fun p hp => ?_)
    have hrp : 0 < ρ p.1 p.2 := hρ_pos p.1 hp.1.1.le p.2
    change ‖ρ p.1 p.2 • b p.2‖ ≤ ‖b p.2‖ ^ 2 * ρ p.1 p.2 + ρ p.1 p.2
    rw [norm_smul, Real.norm_of_nonneg hrp.le]
    nlinarith [sq_nonneg (‖b p.2‖ - 1), norm_nonneg (b p.2)]
  have hJ_int : IntegrableOn (Function.uncurry (fluxVec A b ρ G)) QT :=
    (Aclm.integrable_comp hG_int).add hρb_int
  have hJ_l2 : IntegrableOn
      (fun p : ℝ × Euc d => ‖fluxVec A b ρ G p.1 p.2‖ ^ 2 / ρ p.1 p.2) QT := by
    have hJd : AEStronglyMeasurable
        (fun p : ℝ × Euc d => ‖fluxVec A b ρ G p.1 p.2‖ ^ 2 / ρ p.1 p.2) (volume.restrict QT) := by
      simp_rw [div_eq_mul_inv]
      exact (hJ_int.aestronglyMeasurable.norm.pow 2).mul (real_asm_inv hρ_QT.aestronglyMeasurable)
    refine (((hG_fish.const_mul (‖Aclm‖ ^ 2)).add hb_l2).const_mul 2).mono' hJd
      ((ae_restrict_mem hmQT).mono fun p hp => ?_)
    have hrp : 0 < ρ p.1 p.2 := hρ_pos p.1 hp.1.1.le p.2
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hrp.le), div_le_iff₀ hrp]
    have h1 : ‖fluxVec A b ρ G p.1 p.2‖ ≤ ‖Aclm‖ * ‖G p.1 p.2‖ + ρ p.1 p.2 * ‖b p.2‖ := by
      calc ‖Aclm (G p.1 p.2) + ρ p.1 p.2 • b p.2‖
          ≤ ‖Aclm (G p.1 p.2)‖ + ‖ρ p.1 p.2 • b p.2‖ := norm_add_le _ _
        _ ≤ ‖Aclm‖ * ‖G p.1 p.2‖ + ρ p.1 p.2 * ‖b p.2‖ :=
            add_le_add (Aclm.le_opNorm _) (by rw [norm_smul, Real.norm_of_nonneg hrp.le])
    have h2 : ‖fluxVec A b ρ G p.1 p.2‖ ^ 2 ≤
        2 * ((‖Aclm‖ * ‖G p.1 p.2‖) ^ 2 + (ρ p.1 p.2 * ‖b p.2‖) ^ 2) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖Aclm‖ * ‖G p.1 p.2‖ - ρ p.1 p.2 * ‖b p.2‖)]
    have h3 : ‖Aclm‖ ^ 2 * (‖G p.1 p.2‖ ^ 2 / ρ p.1 p.2) * ρ p.1 p.2 =
        (‖Aclm‖ * ‖G p.1 p.2‖) ^ 2 := by field_simp [hrp.ne']
    change ‖fluxVec A b ρ G p.1 p.2‖ ^ 2 ≤
      2 * (‖Aclm‖ ^ 2 * (‖G p.1 p.2‖ ^ 2 / ρ p.1 p.2) + ‖b p.2‖ ^ 2 * ρ p.1 p.2) * ρ p.1 p.2
    linarith [show (ρ p.1 p.2 * ‖b p.2‖) ^ 2 = ‖b p.2‖ ^ 2 * ρ p.1 p.2 * ρ p.1 p.2 by ring]
  have hgR_cont : Continuous (fun y : Euc d => gradient (fun z => Real.log (R z)) y) := by
    have heq : (fun y : Euc d => gradient (fun z => Real.log (R z)) y) =
        fun y => (R y)⁻¹ • (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ R y) := by
      ext y i
      exact congrArg (fun v : Euc d => v i) (gradient_log_eq hR hR_pos y)
    rw [heq]
    exact (hR.continuous.inv₀ fun y => (hR_pos y).ne').smul
      ((InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hR.continuous_fderiv
        top_enat_ne_zero))
  have hdiss : IntegrableOn
      (fun p : ℝ × Euc d => ‖fluxVec A b ρ G p.1 p.2‖ *
        (‖G p.1 p.2‖ / ρ p.1 p.2 + ‖gradient (fun y => Real.log (R y)) p.2‖)) QT := by
    have hGdiv_asm : AEStronglyMeasurable
        (fun p : ℝ × Euc d => ‖G p.1 p.2‖ / ρ p.1 p.2) (volume.restrict QT) := by
      simp_rw [div_eq_mul_inv]
      exact hG_asm.norm.mul (real_asm_inv hρ_QT.aestronglyMeasurable)
    have hasm : AEStronglyMeasurable
        (fun p : ℝ × Euc d => ‖fluxVec A b ρ G p.1 p.2‖ *
          (‖G p.1 p.2‖ / ρ p.1 p.2 + ‖gradient (fun y => Real.log (R y)) p.2‖))
        (volume.restrict QT) :=
      hJ_int.aestronglyMeasurable.norm.mul
        (hGdiv_asm.add (hgR_cont.comp continuous_snd).norm.aestronglyMeasurable)
    refine ((hJ_l2.add hG_fish).add hR_l2).mono' hasm ((ae_restrict_mem hmQT).mono fun p hp => ?_)
    have hrp : 0 < ρ p.1 p.2 := hρ_pos p.1 hp.1.1.le p.2
    set a := ‖fluxVec A b ρ G p.1 p.2‖
    set g := ‖G p.1 p.2‖
    set c := ‖gradient (fun y => Real.log (R y)) p.2‖
    have ha : 0 ≤ a := norm_nonneg _
    have hg : 0 ≤ g := norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg ha (add_nonneg (div_nonneg hg hrp.le) hc))]
    have hmul : 2 * (a * (g / ρ p.1 p.2 + c)) * ρ p.1 p.2 ≤
        2 * (a ^ 2 / ρ p.1 p.2 + g ^ 2 / ρ p.1 p.2 + c ^ 2 * ρ p.1 p.2) * ρ p.1 p.2 := by
      have hl : 2 * (a * (g / ρ p.1 p.2 + c)) * ρ p.1 p.2 =
          2 * a * g + 2 * a * (c * ρ p.1 p.2) := by field_simp [hrp.ne']
      have hr : 2 * (a ^ 2 / ρ p.1 p.2 + g ^ 2 / ρ p.1 p.2 + c ^ 2 * ρ p.1 p.2) * ρ p.1 p.2 =
          2 * a ^ 2 + 2 * g ^ 2 + 2 * (c * ρ p.1 p.2) ^ 2 := by field_simp [hrp.ne']
      rw [hl, hr]
      nlinarith [sq_nonneg (a - g), sq_nonneg (a - c * ρ p.1 p.2), sq_nonneg g,
        sq_nonneg (c * ρ p.1 p.2)]
    have h2 := le_of_mul_le_mul_right hmul hrp
    change a * (g / ρ p.1 p.2 + c) ≤ a ^ 2 / ρ p.1 p.2 + g ^ 2 / ρ p.1 p.2 + c ^ 2 * ρ p.1 p.2
    linarith
  exact ⟨hG_int, hJ_int, hJ_l2, hdiss⟩

private lemma rho_compact_bounds {d : ℕ} {ρ : ℝ → Euc d → ℝ}
    (hρ_pos : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Ici 0 ×ˢ univ))
    {a b R0 : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hR0 : 0 ≤ R0) (z : Euc d) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ p ∈ Icc a b ×ˢ closedBall z R0, c₀ ≤ ρ p.1 p.2 ∧ ρ p.1 p.2 ≤ C₀ := by
  let K : Set (ℝ × Euc d) := Icc a b ×ˢ closedBall z R0
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall z R0)
  have hne : K.Nonempty := ⟨(a, z), ⟨left_mem_Icc.mpr hab, mem_closedBall_self hR0⟩⟩
  have hc : ContinuousOn (Function.uncurry ρ) K :=
    hρ_cont.mono fun p hp => ⟨ha.trans hp.1.1, trivial⟩
  obtain ⟨pmin, hpmin, hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨pmax, hpmax, hmax⟩ := hK.exists_isMaxOn hne hc
  exact ⟨ρ pmin.1 pmin.2, ρ pmax.1 pmax.2, hρ_pos pmin.1 (ha.trans hpmin.1.1) pmin.2,
    hmin hpmax, fun p hp => ⟨hmin hp, hmax hp⟩⟩

private lemma local_indicator_memLp_two {d : ℕ} {ρ : ℝ → Euc d → ℝ} {V : ℝ → Euc d → Euc d}
    {a T R0 C₀ : ℝ} (ha : 0 < a) (hC₀ : 0 ≤ C₀)
    (hup : ∀ p ∈ Ioc a T ×ˢ closedBall (0 : Euc d) R0, ρ p.1 p.2 ≤ C₀)
    (hρ_pos : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hV_asm : AEStronglyMeasurable (Function.uncurry V) (volume.restrict (Ioc 0 T ×ˢ univ)))
    (hV_l2 : IntegrableOn (fun p : ℝ × Euc d => ‖V p.1 p.2‖ ^ 2 / ρ p.1 p.2) (Ioc 0 T ×ˢ univ))
    (i : Fin d) :
    MemLp ((Ioc a T ×ˢ closedBall (0 : Euc d) R0).indicator (fun p => V p.1 p.2 i)) 2 volume := by
  let Q' : Set (ℝ × Euc d) := Ioc a T ×ˢ closedBall 0 R0
  have hmQ' : MeasurableSet Q' := measurableSet_Ioc.prod measurableSet_closedBall
  have hsub : Q' ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (Ioc_subset_Ioc_left ha.le) (subset_univ _)
  have hasm_i : AEStronglyMeasurable (fun p : ℝ × Euc d => V p.1 p.2 i) (volume.restrict Q') :=
    (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable (hV_asm.mono_set
      hsub)
  have hasm : AEStronglyMeasurable (Q'.indicator (fun p => V p.1 p.2 i)) volume :=
    (aestronglyMeasurable_indicator_iff hmQ').mpr hasm_i
  refine (memLp_two_iff_integrable_sq hasm).mpr ?_
  have heq : (fun p => (Q'.indicator (fun q => V q.1 q.2 i) p) ^ 2) =
      Q'.indicator (fun p => (V p.1 p.2 i) ^ 2) := by
    ext p; by_cases hp : p ∈ Q' <;> simp [hp]
  rw [heq, integrable_indicator_iff hmQ']
  refine ((hV_l2.mono_set hsub).const_mul C₀).mono' (hasm_i.pow 2)
    ((ae_restrict_mem hmQ').mono fun p hp => ?_)
  have hrp : 0 < ρ p.1 p.2 := hρ_pos p.1 (ha.trans hp.1.1).le p.2
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : (V p.1 p.2 i) ^ 2 ≤ ‖V p.1 p.2‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (euc_coord_abs_le _ i) 2
  have h2 : ‖V p.1 p.2‖ ^ 2 ≤ C₀ * (‖V p.1 p.2‖ ^ 2 / ρ p.1 p.2) := by
    rw [mul_div_assoc', le_div_iff₀ hrp, mul_comm]
    exact mul_le_mul_of_nonneg_right (hup p hp) (sq_nonneg _)
  have _ := hC₀; exact h1.trans h2

-- Section 5: Space-time mollification and smooth Fokker-Planck equation

private noncomputable def convTX (d : ℕ) (δ : ℝ) (f : ℝ × Euc d → ℝ) (s : ℝ) (x : Euc d) : ℝ :=
  ∫ p : ℝ × Euc d, molTX d δ ((s, x) - p) * f p

private lemma convTX_reg {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : ℝ × Euc d → ℝ} (hf : Integrable f) :
    Continuous (Function.uncurry (convTX d δ f)) ∧
      (∀ s x, HasDerivAt (fun r => convTX d δ f r x)
        (∫ p : ℝ × Euc d, (deriv (molT δ) (s - p.1) * molX d δ (x - p.2)) * f p) s) ∧
      Continuous (fun q : ℝ × Euc d => deriv (fun r => convTX d δ f r q.2) q.1) ∧
      (∀ s, ContDiff ℝ 1 (convTX d δ f s)) ∧
      (∀ s x (i : Fin d), fderiv ℝ (convTX d δ f s) x (EuclideanSpace.single i 1) =
        ∫ p : ℝ × Euc d,
          (molT δ (s - p.1) * fderiv ℝ (molX d δ) (x - p.2) (EuclideanSpace.single i 1)) *
            f p) := by
  obtain ⟨hK_cd, _, _, hK_cpt, _⟩ := molTX_props d hδ
  obtain ⟨ht_cd, _, _, ht_cpt, _⟩ := molT_props hδ
  obtain ⟨hx_cd, _, _, hx_cpt, _⟩ := molX_props d hδ
  obtain ⟨M0, hM0⟩ := hK_cpt.exists_bound_of_continuous hK_cd.continuous
  obtain ⟨Mt0, hMt0⟩ := ht_cpt.exists_bound_of_continuous ht_cd.continuous
  obtain ⟨Mt1, hMt1⟩ :=
    (ht_cpt.deriv).exists_bound_of_continuous (ht_cd.continuous_deriv one_le_top_enat)
  obtain ⟨Mx0, hMx0⟩ := hx_cpt.exists_bound_of_continuous hx_cd.continuous
  obtain ⟨Mx1, hMx1⟩ := (hx_cpt.fderiv ℝ).exists_bound_of_continuous
    (hx_cd.continuous_fderiv top_enat_ne_zero)
  have hsub_l : ∀ q : ℝ × Euc d, Continuous (fun p : ℝ × Euc d => q - p) :=
    fun _ => continuous_const.sub continuous_id
  have hcont_gen : ∀ g : ℝ × Euc d → ℝ, Continuous g → (∃ C, ∀ z, ‖g z‖ ≤ C) →
      Continuous (fun q : ℝ × Euc d => ∫ p, g (q - p) * f p) := by
    intro g hg ⟨C, hC⟩
    refine continuous_of_dominated
      (fun q => ((hg.comp (hsub_l _)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable))
      (fun _ => Eventually.of_forall fun p => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
      (hf.norm.const_mul C)
      (Eventually.of_forall fun p => (hg.comp (continuous_id.sub continuous_const)).mul
        continuous_const)
  have hcont0 : Continuous (Function.uncurry (convTX d δ f)) :=
    hcont_gen (molTX d δ) hK_cd.continuous ⟨M0, hM0⟩
  have hdt : ∀ s x, HasDerivAt (fun r => convTX d δ f r x)
      (∫ p : ℝ × Euc d, (deriv (molT δ) (s - p.1) * molX d δ (x - p.2)) * f p) s := by
    intro s x
    let F : ℝ → ℝ × Euc d → ℝ := fun r p => (molT δ (r - p.1) * molX d δ (x - p.2)) * f p
    let F' : ℝ → ℝ × Euc d → ℝ := fun r p => (deriv (molT δ) (r - p.1) * molX d δ (x - p.2)) * f p
    have hmt1 : 0 ≤ Mt1 := (norm_nonneg _).trans (hMt1 0)
    have hF_m : ∀ᶠ r in nhds s, AEStronglyMeasurable (F r) volume :=
      Eventually.of_forall fun r =>
        (((ht_cd.continuous.comp (continuous_const.sub continuous_fst)).mul
          (hx_cd.continuous.comp (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
          hf.aestronglyMeasurable)
    have hF_i : Integrable (F s) volume :=
      (hf.norm.const_mul M0).mono'
        ((hK_cd.continuous.comp (hsub_l (s, x))).aestronglyMeasurable.mul
          hf.aestronglyMeasurable)
        (Eventually.of_forall fun p => by
          change ‖molTX d δ ((s, x) - p) * f p‖ ≤ M0 * ‖f p‖
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM0 _) (norm_nonneg _))
    have hF'_m : AEStronglyMeasurable (F' s) volume :=
      (((ht_cd.continuous_deriv one_le_top_enat).comp
        (continuous_const.sub continuous_fst)).mul
        (hx_cd.continuous.comp (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    have hF'_bd : ∀ᵐ p ∂volume, ∀ r ∈ (univ : Set ℝ), ‖F' r p‖ ≤ (Mt1 * Mx0) * ‖f p‖ :=
      Eventually.of_forall fun p r _ => by
        dsimp only [F']; rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hMt1 _) (hMx0 _) (norm_nonneg _) hmt1) (norm_nonneg _)
    have hF_d : ∀ᵐ p ∂volume, ∀ r ∈ (univ : Set ℝ), HasDerivAt (fun r' => F r' p) (F' r p) r :=
      Eventually.of_forall fun p r _ => by
        have h0 : HasDerivAt (molT δ) (deriv (molT δ) (r - p.1)) (r - p.1) :=
          (ht_cd.differentiable top_enat_ne_zero).differentiableAt.hasDerivAt
        have h1 : HasDerivAt (fun r' => molT δ (r' - p.1)) (deriv (molT δ) (r - p.1)) r := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            h0.comp r ((hasDerivAt_id r).sub_const p.1)
        exact (h1.mul_const (molX d δ (x - p.2))).mul_const (f p)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem hF_m hF_i hF'_m hF'_bd
      (hf.norm.const_mul (Mt1 * Mx0)) hF_d).2
  have hdt_cont : Continuous (fun q : ℝ × Euc d => deriv (fun r => convTX d δ f r q.2) q.1) := by
    have heq : (fun q : ℝ × Euc d => deriv (fun r => convTX d δ f r q.2) q.1) =
        fun q => ∫ p, (deriv (molT δ) (q.1 - p.1) * molX d δ (q.2 - p.2)) * f p :=
      funext fun q => (hdt q.1 q.2).deriv
    rw [heq]
    refine hcont_gen (fun z => deriv (molT δ) z.1 * molX d δ z.2)
      (((ht_cd.continuous_deriv one_le_top_enat).comp continuous_fst).mul
        (hx_cd.continuous.comp continuous_snd))
      ⟨Mt1 * Mx0, fun z => by
        rw [norm_mul]
        exact mul_le_mul (hMt1 _) (hMx0 _) (norm_nonneg _) ((norm_nonneg _).trans (hMt1 0))⟩
  have hdx : ∀ s x, HasFDerivAt (convTX d δ f s)
      (∫ p : ℝ × Euc d, (molT δ (s - p.1) * f p) • fderiv ℝ (molX d δ) (x - p.2)) x := by
    intro s x
    have hmt0 : 0 ≤ Mt0 := (norm_nonneg _).trans (hMt0 0)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := univ) univ_mem
      (F := fun z (p : ℝ × Euc d) => molTX d δ ((s, z) - p) * f p)
      (F' := fun z (p : ℝ × Euc d) => (molT δ (s - p.1) * f p) • fderiv ℝ (molX d δ) (z - p.2))
      (bound := fun p => (Mt0 * Mx1) * ‖f p‖)
      (Eventually.of_forall fun z =>
        ((hK_cd.continuous.comp (hsub_l (s, z))).aestronglyMeasurable.mul
          hf.aestronglyMeasurable))
      ((hf.norm.const_mul M0).mono'
        ((hK_cd.continuous.comp (hsub_l (s, x))).aestronglyMeasurable.mul
          hf.aestronglyMeasurable)
        (Eventually.of_forall fun p => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM0 _) (norm_nonneg _)))
      (((ht_cd.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).smul
        ((hx_cd.continuous_fderiv top_enat_ne_zero).comp
          (continuous_const.sub continuous_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun p z _ => by
        rw [norm_smul, norm_mul]
        calc ‖molT δ (s - p.1)‖ * ‖f p‖ * ‖fderiv ℝ (molX d δ) (z - p.2)‖
            = (‖molT δ (s - p.1)‖ * ‖fderiv ℝ (molX d δ) (z - p.2)‖) * ‖f p‖ := by ring
          _ ≤ (Mt0 * Mx1) * ‖f p‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul (hMt0 _) (hMx1 _) (norm_nonneg _) hmt0) (norm_nonneg _))
      (hf.norm.const_mul (Mt0 * Mx1))
      (Eventually.of_forall fun p z _ => by
        have h0 : HasFDerivAt (molX d δ) (fderiv ℝ (molX d δ) (z - p.2)) (z - p.2) :=
          (hx_cd.differentiable top_enat_ne_zero).differentiableAt.hasFDerivAt
        have h1 : HasFDerivAt (fun z' => molX d δ (z' - p.2))
            (fderiv ℝ (molX d δ) (z - p.2)) z := by
          simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
            h0.comp z ((hasFDerivAt_id z).sub_const p.2)
        have h2 := h1.const_smul (molT δ (s - p.1) * f p)
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z' => ?_)
        change molT δ (s - p.1) * molX d δ (z' - p.2) * f p =
          (molT δ (s - p.1) * f p) * molX d δ (z' - p.2)
        ring)
  have hcd_s : ∀ s, ContDiff ℝ 1 (convTX d δ f s) := by
    intro s
    refine contDiff_one_iff_fderiv.mpr ⟨fun x => (hdx s x).differentiableAt, ?_⟩
    have heq : fderiv ℝ (convTX d δ f s) = fun x =>
        ∫ p : ℝ × Euc d, (molT δ (s - p.1) * f p) • fderiv ℝ (molX d δ) (x - p.2) :=
      funext fun x => (hdx s x).fderiv
    rw [heq]
    have hmt0 : 0 ≤ Mt0 := (norm_nonneg _).trans (hMt0 0)
    exact continuous_of_dominated
      (fun x => (((ht_cd.continuous.comp
          (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).smul
        ((hx_cd.continuous_fderiv top_enat_ne_zero).comp
          (continuous_const.sub continuous_snd)).aestronglyMeasurable))
      (fun x => Eventually.of_forall fun p => by
        rw [norm_smul, norm_mul]
        calc ‖molT δ (s - p.1)‖ * ‖f p‖ * ‖fderiv ℝ (molX d δ) (x - p.2)‖
            = (‖molT δ (s - p.1)‖ * ‖fderiv ℝ (molX d δ) (x - p.2)‖) * ‖f p‖ := by ring
          _ ≤ (Mt0 * Mx1) * ‖f p‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul (hMt0 _) (hMx1 _) (norm_nonneg _) hmt0) (norm_nonneg _))
      (hf.norm.const_mul (Mt0 * Mx1))
      (Eventually.of_forall fun p =>
        ((hx_cd.continuous_fderiv top_enat_ne_zero).comp
          (continuous_id.sub (continuous_const : Continuous fun _ : Euc d => p.2))).const_smul
          (molT δ (s - p.1) * f p))
  have hdx_i : ∀ s x (i : Fin d),
      fderiv ℝ (convTX d δ f s) x (EuclideanSpace.single i 1) =
        ∫ p : ℝ × Euc d,
          (molT δ (s - p.1) * fderiv ℝ (molX d δ) (x - p.2) (EuclideanSpace.single i 1)) *
            f p := by
    intro s x i
    let ei : Euc d := EuclideanSpace.single i 1
    let ev : (Euc d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ei
    have hmt0 : 0 ≤ Mt0 := (norm_nonneg _).trans (hMt0 0)
    have hint_clm : Integrable
        (fun p : ℝ × Euc d => (molT δ (s - p.1) * f p) • fderiv ℝ (molX d δ) (x - p.2)) :=
      (hf.norm.const_mul (Mt0 * Mx1)).mono'
        (((ht_cd.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
          hf.aestronglyMeasurable).smul
          ((hx_cd.continuous_fderiv top_enat_ne_zero).comp
            (continuous_const.sub continuous_snd)).aestronglyMeasurable)
        (Eventually.of_forall fun p => by
          rw [norm_smul, norm_mul]
          calc ‖molT δ (s - p.1)‖ * ‖f p‖ * ‖fderiv ℝ (molX d δ) (x - p.2)‖
              = (‖molT δ (s - p.1)‖ * ‖fderiv ℝ (molX d δ) (x - p.2)‖) * ‖f p‖ := by ring
            _ ≤ (Mt0 * Mx1) * ‖f p‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul (hMt0 _) (hMx1 _) (norm_nonneg _) hmt0) (norm_nonneg _))
    change ev (fderiv ℝ (convTX d δ f s) x) = _
    rw [(hdx s x).fderiv, ← ev.integral_comp_comm hint_clm]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change (molT δ (s - p.1) * f p) *
        fderiv ℝ (molX d δ) (x - p.2) (EuclideanSpace.single i 1) = _
    ring
  exact ⟨hcont0, hdt, hdt_cont, hcd_s, hdx_i⟩

private lemma mol_test_admissible {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (x : Euc d) :
    OMA.S_mo_396520.IsAdmissibleTest d (fun r y => molT δ (s - r) * molX d δ (x - y)) := by
  obtain ⟨ht_cd, _, _, _, _⟩ := molT_props hδ
  obtain ⟨hx_cd, _, hx_sp, _, _⟩ := molX_props d hδ
  let φ : ℝ → Euc d → ℝ := fun r y => molT δ (s - r) * molX d δ (x - y)
  let ψ : Euc d → ℝ := fun y => molX d δ (x - y)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hx_cd.comp (contDiff_const.sub contDiff_id)
  have ha_cd : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => molT δ (s - r)) :=
    ht_cd.comp (contDiff_const.sub contDiff_id)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry φ) :=
    (ha_cd.comp contDiff_fst).mul (hψ_cd.comp contDiff_snd)
  refine ⟨hφ_cd.continuous.continuousOn,
    fun _ _ => contDiff_const.mul (hψ_cd.of_le two_le_top_enat),
    fun y => ((ha_cd.differentiable top_enat_ne_zero).mul_const (ψ y)).differentiableOn,
    ?_, ?_, ?_, ⟨closedBall x δ, isCompact_closedBall x δ, fun r _ => ?_⟩⟩
  · have heq : (fun p : ℝ × Euc d => deriv (fun r => φ r p.2) p.1) =
        fun p => deriv (fun r => molT δ (s - r)) p.1 * ψ p.2 :=
      funext fun p => deriv_mul_const
        ((ha_cd.differentiable top_enat_ne_zero).differentiableAt) (ψ p.2)
    rw [heq]
    exact (((ha_cd.continuous_deriv one_le_top_enat).comp continuous_fst).mul
      (hψ_cd.continuous.comp continuous_snd)).continuousOn
  · have heq : (fun p : ℝ × Euc d => fderiv ℝ (φ p.1) p.2) =
        fun p => molT δ (s - p.1) • fderiv ℝ ψ p.2 :=
      funext fun p => by
        change fderiv ℝ (fun y => molT δ (s - p.1) • ψ y) p.2 = _
        exact fderiv_const_smul ((hψ_cd.differentiable top_enat_ne_zero).differentiableAt)
          (molT δ (s - p.1))
    rw [heq]
    exact ((ha_cd.continuous.comp continuous_fst).smul
      ((hψ_cd.continuous_fderiv top_enat_ne_zero).comp continuous_snd)).continuousOn
  · have heq : (fun p : ℝ × Euc d => iteratedFDeriv ℝ 2 (φ p.1) p.2) =
        fun p => molT δ (s - p.1) • iteratedFDeriv ℝ 2 ψ p.2 :=
      funext fun p => by
        change iteratedFDeriv ℝ 2 (molT δ (s - p.1) • ψ) p.2 = _
        exact iteratedFDeriv_const_smul_apply (a := molT δ (s - p.1))
          ((hψ_cd.of_le two_le_top_enat).contDiffAt (x := p.2))
    rw [heq]
    exact ((ha_cd.continuous.comp continuous_fst).smul
      ((hψ_cd.continuous_iteratedFDeriv two_le_top_enat).comp continuous_snd)).continuousOn
  · refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [Function.mem_support, mul_ne_zero_iff] at hy
    have hm : ‖x - y‖ < δ := mem_ball_zero_iff.mp (hx_sp ▸ Function.mem_support.mpr hy.2)
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hm.le

private lemma convTX_fderiv_rho {d : ℕ} {ρ : ℝ → Euc d → ℝ} {G : ℝ → Euc d → Euc d}
    {T δ : ℝ} (hδ : 0 < δ)
    (hρ_QT : IntegrableOn (Function.uncurry ρ) (Ioc 0 T ×ˢ univ))
    (hG_int : IntegrableOn (Function.uncurry G) (Ioc 0 T ×ˢ univ))
    (hG_weak : ∀ᵐ r ∂(volume.restrict (Ioc 0 T)), OMA.S_mo_396520.IsWeakGrad (ρ r) (G r))
    (s : ℝ) (x : Euc d) (i : Fin d) :
    fderiv ℝ (convTX d δ ((Ioc 0 T ×ˢ univ).indicator (Function.uncurry ρ)) s) x
        (EuclideanSpace.single i 1) =
      convTX d δ ((Ioc 0 T ×ˢ univ).indicator (fun p => G p.1 p.2 i)) s x := by
  let QT : Set (ℝ × Euc d) := Ioc 0 T ×ˢ univ
  have hmQT : MeasurableSet QT := measurableSet_Ioc.prod MeasurableSet.univ
  let ei : Euc d := EuclideanSpace.single i 1
  have hfρ : Integrable (QT.indicator (Function.uncurry ρ)) :=
    (integrable_indicator_iff hmQT).mpr hρ_QT
  have hdx := (convTX_reg hδ hfρ).2.2.2.2 s x i
  rw [hdx]
  obtain ⟨ht_cd, _, _, ht_cpt, _⟩ := molT_props hδ
  obtain ⟨hx_cd, _, _, hx_cpt, _⟩ := molX_props d hδ
  obtain ⟨Mt0, hMt0⟩ := ht_cpt.exists_bound_of_continuous ht_cd.continuous
  obtain ⟨Mx0, hMx0⟩ := hx_cpt.exists_bound_of_continuous hx_cd.continuous
  obtain ⟨Mx1, hMx1⟩ := (hx_cpt.fderiv ℝ).exists_bound_of_continuous
    (hx_cd.continuous_fderiv top_enat_ne_zero)
  have hmt0 : 0 ≤ Mt0 := (norm_nonneg _).trans (hMt0 0)
  have hind1 : (fun p : ℝ × Euc d =>
      (molT δ (s - p.1) * fderiv ℝ (molX d δ) (x - p.2) ei) *
        QT.indicator (Function.uncurry ρ) p) =
      QT.indicator (fun p => molT δ (s - p.1) * (ρ p.1 p.2 * fderiv ℝ (molX d δ) (x - p.2) ei)) :=
        by
    ext p
    by_cases hp : p ∈ QT
    · simp only [indicator_of_mem hp]; dsimp only [Function.uncurry]; ring
    · simp only [indicator_of_notMem hp, mul_zero]
  have hind2 : (fun p : ℝ × Euc d =>
      molTX d δ ((s, x) - p) * QT.indicator (fun q => G q.1 q.2 i) p) =
      QT.indicator (fun p => molT δ (s - p.1) * (molX d δ (x - p.2) * G p.1 p.2 i)) := by
    ext p; by_cases hp : p ∈ QT <;> simp [hp, molTX, mul_assoc]
  have hi1 : IntegrableOn
      (fun p : ℝ × Euc d => molT δ (s - p.1) * (ρ p.1 p.2 * fderiv ℝ (molX d δ) (x - p.2) ei))
      QT := by
    refine (hρ_QT.norm.const_mul (Mt0 * Mx1)).mono'
      (((ht_cd.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
        (hρ_QT.aestronglyMeasurable.mul
          (((hx_cd.continuous_fderiv top_enat_ne_zero).clm_apply continuous_const).comp
            (continuous_const.sub continuous_snd)).aestronglyMeasurable))
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul]
    have hfx : ‖fderiv ℝ (molX d δ) (x - p.2) ei‖ ≤ Mx1 := by
      have h1 := (fderiv ℝ (molX d δ) (x - p.2)).le_opNorm ei
      have hei : ‖ei‖ = 1 := by simp [ei]
      rw [hei, mul_one] at h1
      exact h1.trans (hMx1 (x - p.2))
    calc ‖molT δ (s - p.1)‖ * (‖ρ p.1 p.2‖ * ‖fderiv ℝ (molX d δ) (x - p.2) ei‖)
        = (‖molT δ (s - p.1)‖ * ‖fderiv ℝ (molX d δ) (x - p.2) ei‖) * ‖ρ p.1 p.2‖ := by ring
      _ ≤ (Mt0 * Mx1) * ‖ρ p.1 p.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hMt0 _) hfx (norm_nonneg _) hmt0) (norm_nonneg _)
  have hGi_int : IntegrableOn (fun p : ℝ × Euc d => G p.1 p.2 i) QT :=
    (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp hG_int
  have hi2 : IntegrableOn
      (fun p : ℝ × Euc d => molT δ (s - p.1) * (molX d δ (x - p.2) * G p.1 p.2 i)) QT := by
    refine (hGi_int.norm.const_mul (Mt0 * Mx0)).mono'
      (((ht_cd.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
        (((hx_cd.continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable).mul
          hGi_int.aestronglyMeasurable))
      (Eventually.of_forall fun p => ?_)
    dsimp only; rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hMt0 _) (hMx0 _) (norm_nonneg _) hmt0) (norm_nonneg _)
  change _ = ∫ p, molTX d δ ((s, x) - p) * QT.indicator (fun q => G q.1 q.2 i) p
  rw [hind1, hind2, integral_indicator hmQT, integral_indicator hmQT]
  rw [Measure.volume_eq_prod] at hi1 hi2 ⊢
  rw [setIntegral_prod _ hi1, setIntegral_prod _ hi2]
  simp_rw [setIntegral_univ, integral_const_mul]
  exact integral_congr_ae (hG_weak.mono fun r hr =>
    congrArg (molT δ (s - r) * ·) (weakGrad_molX_conv hr hδ i x))

private lemma convTX_pde {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {b : Euc d → Euc d}
    {ρ : ℝ → Euc d → ℝ} {gradRho G : ℝ → Euc d → Euc d}
    {ε t δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ_lt : δ < min (ε / 2) (1 / 2))
    (hρ_pos : ∀ r ≥ 0, ∀ y, 0 < ρ r y)
    (hρ_QT : IntegrableOn (Function.uncurry ρ) (Ioc 0 (t + 1) ×ˢ univ))
    (hJ_int : IntegrableOn (Function.uncurry (fluxVec A b ρ G)) (Ioc 0 (t + 1) ×ˢ univ))
    (hG_eq : ∀ᵐ r ∂(volume.restrict (Ioc 0 (t + 1))), ∀ᵐ y, G r y = gradRho r y)
    (h_pde : ∀ T > 0, ∀ φ : ℝ → Euc d → ℝ, OMA.S_mo_396520.IsAdmissibleTest d φ →
      Tendsto
        (fun ε' : ℝ =>
          ∫ r in Ioc ε' T, ∫ y,
            (deriv (fun r' => φ r' y) r -
              inner ℝ (Matrix.toEuclideanLin A (OMA.S_mo_396520.gradLog (ρ r) (gradRho r) y) + b y)
                (gradient (φ r) y)) * ρ r y)
        (nhdsWithin 0 (Ioi 0))
        (nhds ((∫ y, φ T y * ρ T y) - ∫ y, φ 0 y * ρ 0 y)))
    {s : ℝ} (hs : s ∈ Icc ε t) (x : Euc d) :
    deriv (fun s' =>
        convTX d δ ((Ioc 0 (t + 1) ×ˢ univ).indicator (Function.uncurry ρ)) s' x) s =
      ∑ i : Fin d,
        fderiv ℝ
          (convTX d δ ((Ioc 0 (t + 1) ×ˢ univ).indicator (fun p => fluxVec A b ρ G p.1 p.2 i)) s)
          x (EuclideanSpace.single i 1) := by
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith [hs.1, hs.2]
  let QT : Set (ℝ × Euc d) := Ioc 0 T ×ˢ univ
  have hmQT : MeasurableSet QT := measurableSet_Ioc.prod MeasurableSet.univ
  have hδε : δ < ε / 2 := hδ_lt.trans_le (min_le_left _ _)
  have hδ1 : δ < 1 / 2 := hδ_lt.trans_le (min_le_right _ _)
  obtain ⟨ht_cd, _, ht_sp, ht_cpt, _⟩ := molT_props hδ
  obtain ⟨hx_cd, _, _, hx_cpt, _⟩ := molX_props d hδ
  let φ : ℝ → Euc d → ℝ := fun r y => molT δ (s - r) * molX d δ (x - y)
  have hmolT_zero : ∀ r, δ ≤ |s - r| → molT δ (s - r) = 0 := by
    intro r hr
    by_contra hne
    have hm0 : s - r ∈ ball (0 : ℝ) δ := ht_sp ▸ Function.mem_support.mpr hne
    have hm : |s - r| < δ := by rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hm0
    linarith
  have hd_molT_zero : ∀ r, δ < |s - r| → deriv (molT δ) (s - r) = 0 := by
    intro r hr
    have hev : (fun z => molT δ z) =ᶠ[nhds (s - r)] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with z hz
      by_contra hne
      have hm0 : z ∈ ball (0 : ℝ) δ := ht_sp ▸ Function.mem_support.mpr hne
      have hm : |z| < δ := by rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hm0
      linarith
    simpa using hev.deriv_eq
  have hφ_low : ∀ r ≤ ε / 2, ∀ y, φ r y = 0 ∧ deriv (fun r' => φ r' y) r = 0 ∧
      gradient (φ r) y = 0 := by
    intro r hr y
    have hgt : δ < |s - r| := lt_of_lt_of_le hδε ((by linarith [hs.1] : ε / 2 ≤ s - r).trans
      (le_abs_self _))
    have hm0 : molT δ (s - r) = 0 := hmolT_zero r hgt.le
    have hdm : deriv (fun r' => φ r' y) r = -deriv (molT δ) (s - r) * molX d δ (x - y) := by
      have h0 : HasDerivAt (molT δ) (deriv (molT δ) (s - r)) (s - r) :=
        (ht_cd.differentiable top_enat_ne_zero).differentiableAt.hasDerivAt
      have h1 : HasDerivAt (fun r' => molT δ (s - r')) (-deriv (molT δ) (s - r)) r := by
        have hc := h0.comp r ((hasDerivAt_id r).const_sub s)
        simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using hc
      exact (h1.mul_const _).deriv
    have hgm : φ r = fun _ => 0 := funext fun z => by simp [φ, hm0]
    refine ⟨by simp [φ, hm0], by rw [hdm, hd_molT_zero r hgt]; ring, ?_⟩
    rw [hgm]; ext i; rw [gradient_coord i]; simp
  have hφT : ∀ y, φ T y = 0 := fun y => by
    have hgt : δ ≤ |s - T| := by
      rw [abs_of_neg (by linarith [hs.2] : s - T < 0)]; linarith [hs.2]
    simp [φ, hmolT_zero T hgt]
  have hpde0 := h_pde T hT φ (mol_test_admissible hδ s x)
  simp_rw [hφT, (hφ_low 0 (by linarith) _).1, zero_mul, integral_zero, sub_self] at hpde0
  let Ig : ℝ → Euc d → ℝ := fun r y =>
    (deriv (fun r' => φ r' y) r -
      inner ℝ (Matrix.toEuclideanLin A (OMA.S_mo_396520.gradLog (ρ r) (gradRho r) y) + b y)
        (gradient (φ r) y)) * ρ r y
  have hconst : (fun ε' : ℝ => ∫ r in Ioc ε' T, ∫ y, Ig r y) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun _ => ∫ r in Ioc 0 T, ∫ y, Ig r y := by
    have hmem : Ioo (0 : ℝ) (min (ε / 2) T) ∈ nhdsWithin 0 (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio (min (ε / 2) T), isOpen_Iio, lt_min (half_pos hε) hT,
        fun r hr => ⟨hr.2, hr.1⟩⟩
    filter_upwards [hmem] with ε' hε'
    have hε'le : ε' ≤ T := hε'.2.le.trans (min_le_right _ _)
    have hε'2 : ε' ≤ ε / 2 := hε'.2.le.trans (min_le_left _ _)
    have hIg0 : ∀ r ∈ Ioc 0 ε', (∫ y, Ig r y) = 0 := fun r hr => by
      have h0 : ∀ y, Ig r y = 0 := fun y => by
        obtain ⟨_, hd0, hg0⟩ := hφ_low r (hr.2.trans hε'2) y
        dsimp only [Ig]; rw [hd0, hg0, inner_zero_right, sub_zero, zero_mul]
      simp_rw [h0, integral_zero]
    have hzero_left : (∫ r in Ioc 0 ε', ∫ y, Ig r y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hIg0
    have hunion : Ioc 0 T = Ioc 0 ε' ∪ Ioc ε' T := (Ioc_union_Ioc_eq_Ioc hε'.1.le hε'le).symm
    have hdisj : Disjoint (Ioc 0 ε') (Ioc ε' T) := Ioc_disjoint_Ioc_of_le le_rfl
    have h0_int : IntegrableOn (fun r => ∫ y, Ig r y) (Ioc 0 ε') :=
      integrableOn_zero.congr_fun (fun r hr => (hIg0 r hr).symm) measurableSet_Ioc
    by_cases hi_r : IntegrableOn (fun r => ∫ y, Ig r y) (Ioc ε' T)
    · rw [hunion, setIntegral_union hdisj measurableSet_Ioc h0_int hi_r, hzero_left, zero_add]
    · have hni : ¬IntegrableOn (fun r => ∫ y, Ig r y) (Ioc 0 T) := fun h =>
        hi_r (h.mono_set (Ioc_subset_Ioc_left hε'.1.le))
      rw [integral_undef hi_r, integral_undef hni]
  have hzero_tot : (∫ r in Ioc 0 T, ∫ y, Ig r y) = 0 := by
    have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun n : ℕ => show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity⟩
    exact tendsto_nhds_unique
      ((tendsto_const_nhds.congr' hconst.symm).comp hseq) (hpde0.comp hseq)
  have hdt_φ : ∀ r y, deriv (fun r' => φ r' y) r =
      -(deriv (molT δ) (s - r) * molX d δ (x - y)) := by
    intro r y
    have h0 : HasDerivAt (molT δ) (deriv (molT δ) (s - r)) (s - r) :=
      (ht_cd.differentiable top_enat_ne_zero).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun r' => molT δ (s - r')) (-deriv (molT δ) (s - r)) r := by
      have hc := h0.comp r ((hasDerivAt_id r).const_sub s)
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using hc
    rw [← neg_mul]; exact (h1.mul_const (molX d δ (x - y))).deriv
  have hgrad_φ : ∀ r y (i : Fin d), gradient (φ r) y i =
      -(molT δ (s - r) * fderiv ℝ (molX d δ) (x - y) (EuclideanSpace.single i 1)) := by
    intro r y i
    rw [gradient_coord i]
    have hcd : DifferentiableAt ℝ (fun z => molX d δ (x - z)) y :=
      ((hx_cd.comp (contDiff_const.sub contDiff_id)).differentiable
        top_enat_ne_zero).differentiableAt
    change fderiv ℝ (molT δ (s - r) • fun z => molX d δ (x - z)) y _ = _
    rw [fderiv_const_smul hcd, smul_apply, smul_eq_mul,
      fderiv_molX_sub_apply, mul_neg]
  obtain ⟨Mt0, hMt0⟩ := ht_cpt.exists_bound_of_continuous ht_cd.continuous
  obtain ⟨Mt1, hMt1⟩ :=
    (ht_cpt.deriv).exists_bound_of_continuous (ht_cd.continuous_deriv one_le_top_enat)
  obtain ⟨Mx0, hMx0⟩ := hx_cpt.exists_bound_of_continuous hx_cd.continuous
  obtain ⟨Mx1, hMx1⟩ := (hx_cpt.fderiv ℝ).exists_bound_of_continuous
    (hx_cd.continuous_fderiv top_enat_ne_zero)
  have hmt0 : 0 ≤ Mt0 := (norm_nonneg _).trans (hMt0 0)
  have hmt1 : 0 ≤ Mt1 := (norm_nonneg _).trans (hMt1 0)
  let A_term : ℝ × Euc d → ℝ := fun p =>
    (deriv (molT δ) (s - p.1) * molX d δ (x - p.2)) * ρ p.1 p.2
  let B_term : Fin d → ℝ × Euc d → ℝ := fun i p =>
    (molT δ (s - p.1) * fderiv ℝ (molX d δ) (x - p.2) (EuclideanSpace.single i 1)) *
      fluxVec A b ρ G p.1 p.2 i
  have hA_int : IntegrableOn A_term QT :=
    (hρ_QT.norm.const_mul (Mt1 * Mx0)).mono'
      ((((ht_cd.continuous_deriv one_le_top_enat).comp (continuous_const.sub continuous_fst)).mul
        (hx_cd.continuous.comp (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
        hρ_QT.aestronglyMeasurable)
      (Eventually.of_forall fun p => by
        dsimp only [A_term]; rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hMt1 _) (hMx0 _) (norm_nonneg _) hmt1) (norm_nonneg _))
  have hB_int : ∀ i, IntegrableOn (B_term i) QT := by
    intro i
    let ei : Euc d := EuclideanSpace.single i 1
    have hJi : IntegrableOn (fun p : ℝ × Euc d => fluxVec A b ρ G p.1 p.2 i) QT :=
      (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp hJ_int
    refine (hJi.norm.const_mul (Mt0 * Mx1)).mono'
      (((ht_cd.continuous.comp (continuous_const.sub continuous_fst)).mul
        (((hx_cd.continuous_fderiv top_enat_ne_zero).clm_apply continuous_const).comp
          (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
        hJi.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    dsimp only [B_term]; rw [norm_mul, norm_mul]
    have hfx : ‖fderiv ℝ (molX d δ) (x - p.2) ei‖ ≤ Mx1 := by
      have h1 := ((fderiv ℝ (molX d δ) (x - p.2)).le_opNorm ei)
      have hei : ‖ei‖ = 1 := by simp [ei]
      rw [hei, mul_one] at h1
      exact h1.trans (hMx1 (x - p.2))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hMt0 _) hfx (norm_nonneg _) hmt0) (norm_nonneg _)
  have hsumB_int : IntegrableOn (fun p => ∑ i : Fin d, B_term i p) QT :=
    integrable_finsetSum _ fun i _ => hB_int i
  have hrewrite : (∫ r in Ioc 0 T, ∫ y, Ig r y) =
      (∫ p in QT, (-A_term p + ∑ i : Fin d, B_term i p)) := by
    have hAB : IntegrableOn (fun p =>
      -A_term p + ∑ i : Fin d, B_term i p) QT (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hA_int.neg.add hsumB_int
    rw [Measure.volume_eq_prod, setIntegral_prod _ hAB]
    simp_rw [setIntegral_univ]
    refine integral_congr_ae (((ae_restrict_mem measurableSet_Ioc).and hG_eq).mono fun r ⟨hr,
      hreq⟩ =>
      integral_congr_ae (hreq.mono fun y hyeq => ?_))
    dsimp only [Ig, A_term, B_term]
    have hgl : OMA.S_mo_396520.gradLog (ρ r) (gradRho r) y =
        OMA.S_mo_396520.gradLog (ρ r) (G r) y := by
      simp only [OMA.S_mo_396520.gradLog, hyeq]
    rw [hgl, sub_mul, inner_flux_eq A b ρ G (hρ_pos r hr.1.le y), hdt_φ, PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, hgrad_φ, neg_mul, Finset.sum_neg_distrib]
    ring
  have hAn : IntegrableOn (fun p => -A_term p) QT := hA_int.neg
  rw [hrewrite, integral_add hAn hsumB_int, integral_neg,
    integral_finsetSum _ fun i _ => hB_int i] at hzero_tot
  have hlhs : deriv (fun s' => convTX d δ (QT.indicator (Function.uncurry ρ)) s' x) s =
      ∫ p in QT, A_term p := by
    have hfρ : Integrable (QT.indicator (Function.uncurry ρ)) :=
      (integrable_indicator_iff hmQT).mpr hρ_QT
    rw [((convTX_reg hδ hfρ).2.1 s x).deriv, ← integral_indicator hmQT]
    exact integral_congr_ae (Eventually.of_forall fun p => by
      by_cases hp : p ∈ QT <;> simp [hp, A_term, Function.uncurry])
  have hrhs : ∀ i : Fin d,
      fderiv ℝ (convTX d δ (QT.indicator (fun p => fluxVec A b ρ G p.1 p.2 i)) s) x
        (EuclideanSpace.single i 1) = ∫ p in QT, B_term i p := by
    intro i
    have hfJ : Integrable (QT.indicator (fun p => fluxVec A b ρ G p.1 p.2 i)) :=
      (integrable_indicator_iff hmQT).mpr ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp
        hJ_int)
    rw [(convTX_reg hδ hfJ).2.2.2.2 s x i, ← integral_indicator hmQT]
    exact integral_congr_ae (Eventually.of_forall fun p => by
      by_cases hp : p ∈ QT <;> simp [hp, B_term])
  have hsum_r : (∑ i : Fin d, fderiv ℝ (convTX d δ (QT.indicator (fun p =>
    fluxVec A b ρ G p.1 p.2 i)) s) x (EuclideanSpace.single i 1)) = ∑ i : Fin d, ∫ p in QT,
    B_term i p :=
    Finset.sum_congr rfl fun i _ => hrhs i
  rw [hlhs, hsum_r]
  linarith

private lemma convTX_box_props {d : ℕ} {ρ : ℝ → Euc d → ℝ} {ε t : ℝ}
    (hε : 0 < ε) (hεt : ε < t)
    (hρ_pos : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Ici 0 ×ˢ univ)) :
    (∀ {δ : ℝ}, 0 < δ → δ < min (ε / 2) (1 / 2) → ∀ s ∈ Icc ε t, ∀ x,
      0 < convTX d δ ((Ioc 0 (t + 1) ×ˢ univ).indicator (Function.uncurry ρ)) s x) ∧
    (∀ {N : ℝ}, 0 < N → ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      (∀ {δ : ℝ}, 0 < δ → δ < min (ε / 2) (1 / 2) →
        ∀ p ∈ Icc ε t ×ˢ closedBall (0 : Euc d) (2 * N),
          c₀ ≤ convTX d δ ((Ioc 0 (t + 1) ×ˢ univ).indicator (Function.uncurry ρ)) p.1 p.2 ∧
          convTX d δ ((Ioc 0 (t + 1) ×ˢ univ).indicator (Function.uncurry ρ)) p.1 p.2 ≤ C₀) ∧
      (∀ p ∈ Icc (ε / 2) (t + 1) ×ˢ closedBall (0 : Euc d) (2 * N + 1),
          c₀ ≤ ρ p.1 p.2 ∧ ρ p.1 p.2 ≤ C₀)) ∧
    (∀ {δ : ℝ}, 0 < δ → δ < min (ε / 2) (1 / 2) → ∀ {N : ℝ} (f : ℝ × Euc d → ℝ),
      ∀ p ∈ Icc ε t ×ˢ closedBall (0 : Euc d) (2 * N),
        convTX d δ ((Ioc 0 (t + 1) ×ˢ univ).indicator f) p.1 p.2 =
          convTX d δ ((Ioc (ε / 2) (t + 1) ×ˢ closedBall 0 (2 * N + 1)).indicator f) p.1 p.2) ∧
    (∀ {δs : ℕ → ℝ}, (∀ k, 0 < δs k) → (∀ k, δs k < min (ε / 2) (1 / 2)) →
      Tendsto δs atTop (nhds 0) → ∀ s ∈ Icc ε t, ∀ x,
        Tendsto (fun k =>
          convTX d (δs k) ((Ioc 0 (t + 1) ×ˢ univ).indicator (Function.uncurry ρ)) s x)
          atTop (nhds (ρ s x))) := by
  let T : ℝ := t + 1
  let QT : Set (ℝ × Euc d) := Ioc 0 T ×ˢ univ
  have hmem_supp : ∀ {δ s : ℝ} {x : Euc d} {q : ℝ × Euc d},
      0 < δ → δ < min (ε / 2) (1 / 2) → s ∈ Icc ε t →
      molTX d δ ((s, x) - q) ≠ 0 →
      q ∈ Ioc (ε / 2) T ×ˢ closedBall x 1 ∧ q ∈ QT ∧ dist (s, x) q < δ := by
    intro δ s x q hδ hδlt hs hne
    have hsp := (molTX_props d hδ).2.2.1 (Function.mem_support.mpr hne)
    rw [mem_ball_zero_iff] at hsp
    have h1 : |s - q.1| < δ := by
      simpa [Real.norm_eq_abs] using (le_max_left ‖s - q.1‖ ‖x - q.2‖).trans_lt hsp
    have h2 : ‖x - q.2‖ < δ := (le_max_right ‖s - q.1‖ ‖x - q.2‖).trans_lt hsp
    have hδε : δ < ε / 2 := hδlt.trans_le (min_le_left _ _)
    have hδ1 : δ < 1 / 2 := hδlt.trans_le (min_le_right _ _)
    rw [abs_lt] at h1
    have hq1 : q.1 ∈ Ioc (ε / 2) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hq2 : q.2 ∈ closedBall x 1 := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]; linarith
    exact ⟨⟨hq1, hq2⟩, ⟨⟨by linarith [hq1.1], hq1.2⟩, trivial⟩, by rwa [dist_eq_norm]⟩
  have hbd_gen : ∀ {δ s c₀ C₀ : ℝ} {x : Euc d},
      0 < δ → δ < min (ε / 2) (1 / 2) → s ∈ Icc ε t →
      (∀ q ∈ Icc (ε / 2) T ×ˢ closedBall x 1, c₀ ≤ ρ q.1 q.2 ∧ ρ q.1 q.2 ≤ C₀) →
      c₀ ≤ convTX d δ (QT.indicator (Function.uncurry ρ)) s x ∧
        convTX d δ (QT.indicator (Function.uncurry ρ)) s x ≤ C₀ := by
    intro δ s c₀ C₀ x hδ hδlt hs hbd
    obtain ⟨hK_cd, hK_nn, _, hK_cpt, hK_int⟩ := molTX_props d hδ
    have hKi : Integrable (fun q : ℝ × Euc d => molTX d δ ((s, x) - q)) := by
      have hti : Integrable (fun r : ℝ => molT δ (s - r)) :=
        ((molT_props hδ).1.continuous.integrable_of_hasCompactSupport
          (molT_props hδ).2.2.2.1).comp_sub_left s
      have hxi : Integrable (fun y : Euc d => molX d δ (x - y)) :=
        ((molX_props d hδ).1.continuous.integrable_of_hasCompactSupport
          (molX_props d hδ).2.2.2.1).comp_sub_left x
      rw [Measure.volume_eq_prod]; exact hti.mul_prod hxi
    have hKi1 : (∫ q : ℝ × Euc d, molTX d δ ((s, x) - q)) = 1 := by
      change (∫ q : ℝ × Euc d, molT δ (s - q.1) * molX d δ (x - q.2)) = 1
      rw [Measure.volume_eq_prod, integral_prod_mul (fun r : ℝ =>
        molT δ (s - r)) (fun y : Euc d => molX d δ (x - y)),
        integral_sub_left_eq_self (molT δ) volume s,
        integral_sub_left_eq_self (molX d δ) volume x,
        (molT_props hδ).2.2.2.2, (molX_props d hδ).2.2.2.2, one_mul]
    have hasm_ρ : AEStronglyMeasurable (QT.indicator (Function.uncurry ρ)) volume :=
      (aestronglyMeasurable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
        ((hρ_cont.mono (fun _ hp => ⟨hp.1.1.le, trivial⟩)).aestronglyMeasurable
          (measurableSet_Ioc.prod MeasurableSet.univ))
    have hfi : Integrable (fun q : ℝ × Euc d =>
        molTX d δ ((s, x) - q) * QT.indicator (Function.uncurry ρ) q) :=
      (hKi.mul_const (max |c₀| |C₀|)).mono' (hKi.aestronglyMeasurable.mul hasm_ρ)
        (Eventually.of_forall fun q => by
          by_cases hne : molTX d δ ((s, x) - q) = 0
          · simp [hne]
          · obtain ⟨hq1, hq2, _⟩ := hmem_supp hδ hδlt hs hne
            have hb := hbd q ⟨Ioc_subset_Icc_self hq1.1, hq1.2⟩
            rw [indicator_of_mem hq2, norm_mul, Real.norm_of_nonneg (hK_nn _), Real.norm_eq_abs]
            dsimp only [Function.uncurry]; refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,
              ?_⟩) (hK_nn _)
            · linarith [hb.1, neg_abs_le c₀, le_max_left |c₀| |C₀|]
            · linarith [hb.2, le_abs_self C₀, le_max_right |c₀| |C₀|])
    have hlo : c₀ ≤ convTX d δ (QT.indicator (Function.uncurry ρ)) s x := by
      have hc : c₀ = ∫ q : ℝ × Euc d, molTX d δ ((s, x) - q) * c₀ := by
        rw [integral_mul_const, hKi1, one_mul]
      conv_lhs => rw [hc]
      refine integral_mono (hKi.mul_const c₀) hfi fun q => ?_
      dsimp only
      by_cases hne : molTX d δ ((s, x) - q) = 0
      · simp [hne]
      · obtain ⟨hq1, hq2, _⟩ := hmem_supp hδ hδlt hs hne
        rw [indicator_of_mem hq2]
        exact mul_le_mul_of_nonneg_left (hbd q ⟨Ioc_subset_Icc_self hq1.1, hq1.2⟩).1 (hK_nn _)
    have hhi : convTX d δ (QT.indicator (Function.uncurry ρ)) s x ≤ C₀ := by
      have hc : C₀ = ∫ q : ℝ × Euc d, molTX d δ ((s, x) - q) * C₀ := by
        rw [integral_mul_const, hKi1, one_mul]
      conv_rhs => rw [hc]
      refine integral_mono hfi (hKi.mul_const C₀) fun q => ?_
      dsimp only
      by_cases hne : molTX d δ ((s, x) - q) = 0
      · simp [hne]
      · obtain ⟨hq1, hq2, _⟩ := hmem_supp hδ hδlt hs hne
        rw [indicator_of_mem hq2]
        exact mul_le_mul_of_nonneg_left (hbd q ⟨Ioc_subset_Icc_self hq1.1, hq1.2⟩).2 (hK_nn _)
    exact ⟨hlo, hhi⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ hδ hδlt s hs x
    obtain ⟨c₀, C₀, hc₀, _, hbd⟩ := rho_compact_bounds hρ_pos hρ_cont (half_pos hε).le
      (by linarith : ε / 2 ≤ T) zero_le_one x
    exact hc₀.trans_le (hbd_gen hδ hδlt hs hbd).1
  · intro N hN
    obtain ⟨c₀, C₀, hc₀, hle, hbd⟩ := rho_compact_bounds hρ_pos hρ_cont (half_pos hε).le
      (by linarith : ε / 2 ≤ T) (by linarith : 0 ≤ 2 * N + 1) 0
    refine ⟨c₀, C₀, hc₀, hle, fun hδ hδlt p hp => hbd_gen hδ hδlt hp.1 fun q hq => hbd q
      ⟨hq.1, ?_⟩, hbd⟩
    rw [mem_closedBall_zero_iff]
    have hx : ‖p.2‖ ≤ 2 * N := mem_closedBall_zero_iff.mp hp.2
    have hqx : ‖q.2 - p.2‖ ≤ 1 := by simpa [dist_eq_norm] using hq.2
    have htri : ‖q.2‖ ≤ ‖q.2 - p.2‖ + ‖p.2‖ := by simpa using norm_add_le (q.2 - p.2) p.2
    linarith
  · intro δ hδ hδlt N f p hp
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    by_cases hne : molTX d δ ((p.1, p.2) - q) = 0
    · simp [hne]
    · obtain ⟨hq1, hq2, _⟩ := hmem_supp hδ hδlt hp.1 hne
      have hqB : q.2 ∈ closedBall (0 : Euc d) (2 * N + 1) := by
        rw [mem_closedBall_zero_iff]
        have hx : ‖p.2‖ ≤ 2 * N := mem_closedBall_zero_iff.mp hp.2
        have hqx : ‖q.2 - p.2‖ ≤ 1 := by simpa [dist_eq_norm] using hq1.2
        have htri : ‖q.2‖ ≤ ‖q.2 - p.2‖ + ‖p.2‖ := by simpa using norm_add_le (q.2 - p.2) p.2
        linarith
      have hqQ' : q ∈ Ioc (ε / 2) T ×ˢ closedBall (0 : Euc d) (2 * N + 1) := ⟨hq1.1, hqB⟩
      rw [indicator_of_mem hq2, indicator_of_mem hqQ']
  · intro δs hδs hδslt hδst s hs x
    rw [Metric.tendsto_atTop]
    intro η hη
    have hcont_at : ContinuousAt (Function.uncurry ρ) (s, x) :=
      hρ_cont.continuousAt (mem_nhds_iff.mpr
        ⟨Ioi 0 ×ˢ univ, fun _ hp => ⟨le_of_lt hp.1, trivial⟩,
          isOpen_Ioi.prod isOpen_univ, ⟨lt_of_lt_of_le hε hs.1, trivial⟩⟩)
    obtain ⟨r0, hr0, hrρ⟩ := Metric.continuousAt_iff.mp hcont_at (η / 2) (half_pos hη)
    obtain ⟨c₀, C₀, _, _, hbd⟩ := rho_compact_bounds hρ_pos hρ_cont (half_pos hε).le
      (by linarith : ε / 2 ≤ T) zero_le_one x
    obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hδst.eventually (gt_mem_nhds hr0))
    refine ⟨K0, fun k hk => ?_⟩
    have hrk : δs k < r0 := hK0 k hk
    have hpt : convTX d (δs k) (QT.indicator (Function.uncurry ρ)) s x ∈
        Icc (ρ s x - η / 2) (ρ s x + η / 2) := by
      obtain ⟨hK_cd, hK_nn, _, hK_cpt, hK_int⟩ := molTX_props d (hδs k)
      have hKi : Integrable (fun q : ℝ × Euc d => molTX d (δs k) ((s, x) - q)) := by
        have hti : Integrable (fun r : ℝ => molT (δs k) (s - r)) :=
          ((molT_props (hδs k)).1.continuous.integrable_of_hasCompactSupport
            (molT_props (hδs k)).2.2.2.1).comp_sub_left s
        have hxi : Integrable (fun y : Euc d => molX d (δs k) (x - y)) :=
          ((molX_props d (hδs k)).1.continuous.integrable_of_hasCompactSupport
            (molX_props d (hδs k)).2.2.2.1).comp_sub_left x
        rw [Measure.volume_eq_prod]; exact hti.mul_prod hxi
      have hKi1 : (∫ q : ℝ × Euc d, molTX d (δs k) ((s, x) - q)) = 1 := by
        change (∫ q : ℝ × Euc d, molT (δs k) (s - q.1) * molX d (δs k) (x - q.2)) = 1
        rw [Measure.volume_eq_prod, integral_prod_mul (fun r : ℝ =>
          molT (δs k) (s - r)) (fun y : Euc d => molX d (δs k) (x - y)),
          integral_sub_left_eq_self (molT (δs k)) volume s,
          integral_sub_left_eq_self (molX d (δs k)) volume x,
          (molT_props (hδs k)).2.2.2.2, (molX_props d (hδs k)).2.2.2.2, one_mul]
      have hasm_ρ : AEStronglyMeasurable (QT.indicator (Function.uncurry ρ)) volume :=
        (aestronglyMeasurable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
          ((hρ_cont.mono (fun _ hp => ⟨hp.1.1.le, trivial⟩)).aestronglyMeasurable
            (measurableSet_Ioc.prod MeasurableSet.univ))
      have hfi : Integrable (fun q : ℝ × Euc d =>
          molTX d (δs k) ((s, x) - q) * QT.indicator (Function.uncurry ρ) q) :=
        (hKi.mul_const (max |c₀| |C₀|)).mono' (hKi.aestronglyMeasurable.mul hasm_ρ)
          (Eventually.of_forall fun q => by
            by_cases hne : molTX d (δs k) ((s, x) - q) = 0
            · simp [hne]
            · obtain ⟨hq1, hq2, _⟩ := hmem_supp (hδs k) (hδslt k) hs hne
              have hb := hbd q ⟨Ioc_subset_Icc_self hq1.1, hq1.2⟩
              rw [indicator_of_mem hq2, norm_mul, Real.norm_of_nonneg (hK_nn _), Real.norm_eq_abs]
              dsimp only [Function.uncurry]; refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,
                ?_⟩) (hK_nn _)
              · linarith [hb.1, neg_abs_le c₀, le_max_left |c₀| |C₀|]
              · linarith [hb.2, le_abs_self C₀, le_max_right |c₀| |C₀|])
      have hsub_eq : convTX d (δs k) (QT.indicator (Function.uncurry ρ)) s x - ρ s x =
          ∫ q : ℝ × Euc d, molTX d (δs k) ((s, x) - q) *
            (QT.indicator (Function.uncurry ρ) q - ρ s x) := by
        have hc : ρ s x = ∫ q : ℝ × Euc d, molTX d (δs k) ((s, x) - q) * ρ s x := by
          rw [integral_mul_const, hKi1, one_mul]
        conv_lhs => rw [convTX, hc]
        rw [← integral_sub hfi (hKi.mul_const (ρ s x))]
        exact integral_congr_ae (Eventually.of_forall fun q => by dsimp only; ring)
      have habs : |convTX d (δs k) (QT.indicator (Function.uncurry ρ)) s x - ρ s x| ≤ η / 2 := by
        rw [hsub_eq, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hrhs : η / 2 = ∫ q : ℝ × Euc d, molTX d (δs k) ((s, x) - q) * (η / 2) := by
          rw [integral_mul_const, hKi1, one_mul]
        conv_rhs => rw [hrhs]
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hKi.mul_const (η / 2)) (Eventually.of_forall fun q => ?_)
        dsimp only
        by_cases hne : molTX d (δs k) ((s, x) - q) = 0
        · simp [hne]
        · obtain ⟨_, hq2, hdist⟩ := hmem_supp (hδs k) (hδslt k) hs hne
          rw [indicator_of_mem hq2, norm_mul, Real.norm_of_nonneg (hK_nn _)]
          have hdq : |ρ q.1 q.2 - ρ s x| ≤ η / 2 :=
            Real.dist_eq (ρ q.1 q.2) (ρ s x) ▸
              (hrρ (by rw [dist_comm]; exact hdist.trans hrk)).le
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hdq (hK_nn _)
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hpt.1], by linarith [hpt.2]⟩

-- Section 6: Truncated entropy dissipation identity and the four limit passages

private lemma l2_cauchy_schwarz {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, |u x * v x| ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * ∫ x, v x ^ 2 ∂μ := by
  have hu2 : Integrable (fun x => u x ^ 2) μ :=
    (hu.integrable_mul hu).congr (Eventually.of_forall fun x => (sq (u x)).symm)
  have hv2 : Integrable (fun x => v x ^ 2) μ :=
    (hv.integrable_mul hv).congr (Eventually.of_forall fun x => (sq (v x)).symm)
  have huv : Integrable (fun x => |u x * v x|) μ := (hu.integrable_mul hv).abs
  set A := ∫ x, u x ^ 2 ∂μ
  set B := ∫ x, v x ^ 2 ∂μ
  set C := ∫ x, |u x * v x| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  by_cases hA0 : A = 0
  · have hae0 : ∀ᵐ x ∂μ, u x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu2).mp hA0
    have hC0 : C = 0 := integral_eq_zero_of_ae (hae0.mono fun x hx => by
      simp [sq_eq_zero_iff.mp hx])
    simp [hC0, hA0]
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hquad : ∀ τ : ℝ, 0 ≤ A * τ ^ 2 - 2 * C * τ + B := by
      intro τ
      have hnn : 0 ≤ ∫ x, (τ * |u x| - |v x|) ^ 2 ∂μ :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun x => (τ * |u x| - |v x|) ^ 2) =
          fun x => (τ ^ 2 * u x ^ 2 - 2 * τ * |u x * v x|) + v x ^ 2 := by
        ext x; rw [abs_mul]; nlinarith [sq_abs (u x), sq_abs (v x)]
      have hi1 : Integrable (fun x => τ ^ 2 * u x ^ 2 - 2 * τ * |u x * v x|) μ :=
        (hu2.const_mul (τ ^ 2)).sub (huv.const_mul (2 * τ))
      rw [hexp, integral_add hi1 hv2, integral_sub (hu2.const_mul _) (huv.const_mul _),
        integral_const_mul, integral_const_mul] at hnn
      linarith
    have hsp := hquad (C / A)
    have hmul : 0 ≤ (A * (C / A) ^ 2 - 2 * C * (C / A) + B) * A :=
      mul_nonneg hsp hAp.le
    have hsimp : (A * (C / A) ^ 2 - 2 * C * (C / A) + B) * A = A * B - C ^ 2 := by
      field_simp [hAp.ne']; ring
    rw [hsimp] at hmul
    have _ := hB; have _ := hC
    linarith

private lemma tendsto_setIntegral_bdd_l2_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hmS : MeasurableSet S)
    {ak : ℕ → α → ℝ} {a : α → ℝ} {Ca : ℝ} (hCa : 0 ≤ Ca)
    (hak_asm : ∀ k, AEStronglyMeasurable (ak k) (μ.restrict S))
    (hak_bd : ∀ k, ∀ x ∈ S, |ak k x| ≤ Ca)
    (hak_tend : ∀ x ∈ S, Tendsto (fun k => ak k x) atTop (nhds (a x)))
    {bk : ℕ → α → ℝ} {b : α → ℝ}
    (hbk_lp : ∀ k, MemLp (bk k) 2 (μ.restrict S)) (hb_lp : MemLp b 2 (μ.restrict S))
    (hbk_tend : Tendsto (fun k => ∫ x in S, (bk k x - b x) ^ 2 ∂μ) atTop (nhds 0))
    {ck : ℕ → α → ℝ} {c : α → ℝ}
    (hck_lp : ∀ k, MemLp (ck k) 2 (μ.restrict S)) (hc_lp : MemLp c 2 (μ.restrict S))
    (hck_tend : Tendsto (fun k => ∫ x in S, (ck k x - c x) ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x in S, ak k x * bk k x * ck k x ∂μ) atTop
      (nhds (∫ x in S, a x * b x * c x ∂μ)) := by
  let ν := μ.restrict S
  have ha_asm : AEStronglyMeasurable a ν :=
    aestronglyMeasurable_of_tendsto_ae atTop hak_asm
      ((ae_restrict_mem hmS).mono fun x hx => hak_tend x hx)
  have ha_bd : ∀ x ∈ S, |a x| ≤ Ca := fun x hx =>
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hak_tend x hx))
      (Eventually.of_forall fun k => hak_bd k x hx)
  have hint_prod : ∀ {p q r : α → ℝ}, AEStronglyMeasurable p ν → (∀ x ∈ S, |p x| ≤ Ca) →
      MemLp q 2 ν → MemLp r 2 ν → Integrable (fun x => p x * q x * r x) ν := by
    intro p q r hpm hpb hql hrl
    refine ((hql.integrable_mul hrl).norm.const_mul Ca).mono'
      ((hpm.mul hql.aestronglyMeasurable).mul hrl.aestronglyMeasurable)
      ((ae_restrict_mem hmS).mono fun x hx => ?_)
    rw [mul_assoc, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hpb x hx) (norm_nonneg _)
  have ht1 : Tendsto (fun k => ∫ x, Ca * |(bk k x - b x) * ck k x| ∂ν) atTop (nhds 0) := by
    have hc2_int : Integrable (fun x => c x ^ 2) ν :=
      (hc_lp.integrable_mul hc_lp).congr (Eventually.of_forall fun x => (sq (c x)).symm)
    have hck2_tend : Tendsto (fun k =>
        2 * (∫ x, (ck k x - c x) ^ 2 ∂ν) + 2 * ∫ x, c x ^ 2 ∂ν) atTop
        (nhds (2 * 0 + 2 * ∫ x, c x ^ 2 ∂ν)) :=
      (hck_tend.const_mul 2).add tendsto_const_nhds
    have h0mul : Tendsto (fun k => (∫ x, (bk k x - b x) ^ 2 ∂ν) *
        (2 * (∫ x, (ck k x - c x) ^ 2 ∂ν) + 2 * ∫ x, c x ^ 2 ∂ν)) atTop (nhds 0) := by
      simpa using hbk_tend.mul hck2_tend
    have hprod_t : Tendsto (fun k => Real.sqrt ((∫ x, (bk k x - b x) ^ 2 ∂ν) *
        (2 * (∫ x, (ck k x - c x) ^ 2 ∂ν) + 2 * ∫ x, c x ^ 2 ∂ν))) atTop (nhds 0) := by
      simpa only [Function.comp_def,
        Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h0mul
    refine squeeze_zero (fun k => integral_nonneg fun _ => mul_nonneg hCa (abs_nonneg _))
      (fun k => ?_) (by simpa using hprod_t.const_mul Ca)
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hCa
    have hcs := l2_cauchy_schwarz ν ((hbk_lp k).sub hb_lp) (hck_lp k)
    have hck2_le : (∫ x, ck k x ^ 2 ∂ν) ≤
        2 * (∫ x, (ck k x - c x) ^ 2 ∂ν) + 2 * ∫ x, c x ^ 2 ∂ν := by
      have hd2 : Integrable (fun x => (ck k x - c x) ^ 2) ν :=
        (((hck_lp k).sub hc_lp).integrable_mul ((hck_lp k).sub hc_lp)).congr
          (Eventually.of_forall fun x => (sq _).symm)
      have hck2 : Integrable (fun x => ck k x ^ 2) ν :=
        ((hck_lp k).integrable_mul (hck_lp k)).congr (Eventually.of_forall fun x => (sq _).symm)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hd2.const_mul 2)
        (hc2_int.const_mul 2)]
      exact integral_mono hck2 ((hd2.const_mul 2).add (hc2_int.const_mul 2)) fun x => by
        dsimp only; nlinarith [sq_nonneg (ck k x - 2 * c x)]
    have hle := hcs.trans (mul_le_mul_of_nonneg_left hck2_le
      (integral_nonneg fun _ => sq_nonneg _))
    exact (Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt hle)
  have ht2 : Tendsto (fun k => ∫ x, Ca * |b x * (ck k x - c x)| ∂ν) atTop (nhds 0) := by
    have hprod_t : Tendsto (fun k => Ca * Real.sqrt ((∫ x, b x ^ 2 ∂ν) *
        ∫ x, (ck k x - c x) ^ 2 ∂ν)) atTop (nhds 0) := by
      have h0m : Tendsto (fun k =>
        (∫ x, b x ^ 2 ∂ν) * ∫ x, (ck k x - c x) ^ 2 ∂ν) atTop (nhds 0) := by
        simpa using hck_tend.const_mul (∫ x, b x ^ 2 ∂ν)
      simpa only [Function.comp_def, Real.sqrt_zero,
        mul_zero] using ((Real.continuous_sqrt.tendsto 0).comp h0m).const_mul Ca
    refine squeeze_zero (fun k => integral_nonneg fun _ => mul_nonneg hCa (abs_nonneg _))
      (fun k => ?_) hprod_t
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hCa
    exact (Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (l2_cauchy_schwarz ν hb_lp ((hck_lp k).sub hc_lp)))
  have ht3 : Tendsto (fun k => ∫ x, |ak k x - a x| * |b x * c x| ∂ν) atTop (nhds 0) := by
    have hbc : Integrable (fun x => (2 * Ca) * |b x * c x|) ν :=
      (hb_lp.integrable_mul hc_lp).abs.const_mul (2 * Ca)
    have h := tendsto_integral_filter_of_dominated_convergence
      (fun x => (2 * Ca) * |b x * c x|)
      (Eventually.of_forall fun k =>
        ((hak_asm k).sub ha_asm).norm.mul (hb_lp.integrable_mul hc_lp).abs.aestronglyMeasurable)
      (Eventually.of_forall fun k => (ae_restrict_mem hmS).mono fun x hx => by
        change ‖|ak k x - a x| * |b x * c x|‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (abs_sub _ _).trans (by linarith [hak_bd k x hx, ha_bd x hx]))
      hbc
      ((ae_restrict_mem hmS).mono fun x hx => by
        have h0s : Tendsto (fun k => |ak k x - a x|) atTop (nhds 0) := by
          simpa using ((hak_tend x hx).sub_const (a x)).abs
        simpa using h0s.mul_const |b x * c x|)
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (by simpa only [add_zero] using (ht1.add ht2).add ht3)
  rw [← integral_sub (hint_prod (hak_asm k) (hak_bd k) (hbk_lp k) (hck_lp k))
    (hint_prod ha_asm ha_bd hb_lp hc_lp)]
  have hi1 : Integrable (fun x => Ca * |(bk k x - b x) * ck k x|) ν :=
    (((hbk_lp k).sub hb_lp).integrable_mul (hck_lp k)).abs.const_mul Ca
  have hi2 : Integrable (fun x => Ca * |b x * (ck k x - c x)|) ν :=
    (hb_lp.integrable_mul ((hck_lp k).sub hc_lp)).abs.const_mul Ca
  have hi3 : Integrable (fun x => |ak k x - a x| * |b x * c x|) ν :=
    ((hb_lp.integrable_mul hc_lp).abs.const_mul (2 * Ca)).mono'
      (((hak_asm k).sub ha_asm).norm.mul (hb_lp.integrable_mul hc_lp).abs.aestronglyMeasurable)
      ((ae_restrict_mem hmS).mono fun x hx => by
        change ‖|ak k x - a x| * |b x * c x|‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          ((abs_sub _ _).trans (by linarith [hak_bd k x hx, ha_bd x hx])) (abs_nonneg _))
  have hi12 : Integrable (fun x =>
    Ca * |(bk k x - b x) * ck k x| + Ca * |b x * (ck k x - c x)|) ν := hi1.add hi2
  have hsum_eq : (∫ x, Ca * |(bk k x - b x) * ck k x| ∂ν) +
      (∫ x, Ca * |b x * (ck k x - c x)| ∂ν) + (∫ x, |ak k x - a x| * |b x * c x| ∂ν) =
      ∫ x, ((Ca * |(bk k x - b x) * ck k x| + Ca * |b x * (ck k x - c x)|) +
        |ak k x - a x| * |b x * c x|) ∂ν := by
    rw [integral_add hi12 hi3, integral_add hi1 hi2]
  refine (norm_integral_le_integral_norm _).trans (le_of_le_of_eq
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hi12.add hi3) ((ae_restrict_mem hmS).mono fun x hx => ?_)) hsum_eq.symm)
  dsimp only
  rw [Real.norm_eq_abs]
  have hsp : ak k x * bk k x * ck k x - a x * b x * c x =
      ak k x * ((bk k x - b x) * ck k x) + ak k x * (b x * (ck k x - c x)) +
        (ak k x - a x) * (b x * c x) := by ring
  rw [hsp]
  calc |ak k x * ((bk k x - b x) * ck k x) + ak k x * (b x * (ck k x - c x)) +
          (ak k x - a x) * (b x * c x)|
      ≤ |ak k x * ((bk k x - b x) * ck k x)| + |ak k x * (b x * (ck k x - c x))| +
          |(ak k x - a x) * (b x * c x)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Ca * |(bk k x - b x) * ck k x| + Ca * |b x * (ck k x - c x)| +
          |ak k x - a x| * |b x * c x| := by
        rw [abs_mul (ak k x), abs_mul (ak k x), abs_mul (ak k x - a x)]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (hak_bd k x hx) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hak_bd k x hx) (abs_nonneg _))) le_rfl

private lemma phiTrunc_comp_continuous {X : Type*} [MetricSpace X] [ProperSpace X]
    {M : ℝ} (hM : 0 < M) {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu_pos : ∀ x, 0 < u x) (hv_pos : ∀ x, 0 < v x) :
    Continuous (fun x => phiTrunc M (u x) (v x)) := by
  have heq : (fun x => phiTrunc M (u x) (v x)) = fun x =>
      ∫ θ in Ioc (0 : ℝ) 1,
        (u x - v x) * gTrunc M (Real.log ((v x + θ * (u x - v x)) / v x)) := by
    ext x
    rw [← intervalIntegral.integral_of_le zero_le_one]
    unfold phiTrunc
    by_cases h : u x = v x
    · simp [h]
    · have hne : u x - v x ≠ 0 := sub_ne_zero.mpr h
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun σ => gTrunc M (Real.log ((v x + σ) / v x))) hne (a := 0) (b := 1)
      have hadd := intervalIntegral.integral_comp_add_left
        (fun σ => gTrunc M (Real.log (σ / v x))) (v x) (a := 0) (b := u x - v x)
      have h1 := congrArg ((u x - v x) * ·) hsub
      simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_zero, mul_one] at h1
      rw [hadd, add_zero, add_sub_cancel] at h1
      rw [← h1, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ => by simp only [mul_comm θ]
  rw [heq]
  have hpos_seg : ∀ x, ∀ θ ∈ Ioc (0 : ℝ) 1, 0 < v x + θ * (u x - v x) := fun x θ hθ => by
    have h1 : v x + θ * (u x - v x) = (1 - θ) * v x + θ * u x := by ring
    rw [h1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2) (hv_pos x).le)
      (mul_pos hθ.1 (hu_pos x))
  refine continuous_iff_continuousAt.mpr fun x0 => ?_
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall x0 1).exists_bound_of_continuousOn
    (hu.sub hv).continuousOn
  have hF_asm : ∀ x, AEStronglyMeasurable
      (fun θ : ℝ => (u x - v x) * gTrunc M (Real.log ((v x + θ * (u x - v x)) / v x)))
      (volume.restrict (Ioc 0 1)) := fun x => by
    have hc : ContinuousOn
        (fun θ : ℝ => (u x - v x) * gTrunc M (Real.log ((v x + θ * (u x - v x)) / v x)))
        (Ioc 0 1) :=
      continuousOn_const.mul ((gTrunc_contDiff M).continuous.comp_continuousOn
        (Real.continuousOn_log.comp
          ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).div_const (v x))
          fun θ hθ => (div_pos (hpos_seg x θ hθ) (hv_pos x)).ne'))
    exact hc.aestronglyMeasurable measurableSet_Ioc
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => M * max Cb 0)
    (Eventually.of_forall hF_asm)
    (Filter.eventually_of_mem (closedBall_mem_nhds x0 zero_lt_one) fun x hx =>
      (ae_restrict_mem measurableSet_Ioc).mono fun _ _ => by
        rw [norm_mul, Real.norm_eq_abs (gTrunc M _), mul_comm]
        exact mul_le_mul (abs_gTrunc_le_bound hM _)
          ((hCb x hx).trans (le_max_left _ _)) (norm_nonneg _) hM.le)
    (integrableOn_const measure_Ioc_lt_top.ne)
    ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => by
      have hlin : Continuous (fun x => v x + θ * (u x - v x)) :=
        hv.add (continuous_const.mul (hu.sub hv))
      exact ((hu.sub hv).mul ((gTrunc_contDiff M).continuous.comp
        (Continuous.log (hlin.div hv fun x => (hv_pos x).ne')
          fun x => (div_pos (hpos_seg x θ hθ) (hv_pos x)).ne'))).continuousAt)

private lemma smooth_mollified_identity {d : ℕ}
    {R : Euc d → ℝ} (hR : ContDiff ℝ (⊤ : ℕ∞) R) (hR_pos : ∀ x, 0 < R x)
    {ρδ : ℝ → Euc d → ℝ} {Gδ Jδ : Fin d → ℝ → Euc d → ℝ}
    {ε t M N : ℝ} (hεt : ε < t) (hM : 0 < M) (hN : 0 < N)
    (hρδ_cont : Continuous (Function.uncurry ρδ))
    (hρδ_pos : ∀ s ∈ Icc ε t, ∀ x, 0 < ρδ s x)
    (hρδ_dt : ∀ s x, HasDerivAt (fun r => ρδ r x) (deriv (fun r => ρδ r x) s) s)
    (hρδ_dt_cont : Continuous (fun q : ℝ × Euc d => deriv (fun r => ρδ r q.2) q.1))
    (hρδ_cd : ∀ s, ContDiff ℝ 1 (ρδ s))
    (hρδ_dx : ∀ s x (i : Fin d), fderiv ℝ (ρδ s) x (EuclideanSpace.single i 1) = Gδ i s x)
    (hGδ_cont : ∀ i, Continuous (Function.uncurry (Gδ i)))
    (hJδ_cont : ∀ i, Continuous (Function.uncurry (Jδ i)))
    (hJδ_cd : ∀ i s, ContDiff ℝ 1 (Jδ i s))
    (hpde_δ : ∀ s ∈ Icc ε t, ∀ x,
      deriv (fun r => ρδ r x) s =
        ∑ i : Fin d, fderiv ℝ (Jδ i s) x (EuclideanSpace.single i 1)) :
    (∫ x, cutN d N x * phiTrunc M (ρδ t x) (R x)) -
        (∫ x, cutN d N x * phiTrunc M (ρδ ε x) (R x)) =
      -∫ p in Ioc ε t ×ˢ closedBall (0 : Euc d) (2 * N),
        ∑ i : Fin d,
          (fderiv ℝ (cutN d N) p.2 (EuclideanSpace.single i 1) *
              gTrunc M (Real.log (ρδ p.1 p.2 / R p.2)) * Jδ i p.1 p.2 +
            cutN d N p.2 * hat (Real.log (ρδ p.1 p.2 / R p.2) / M) * (ρδ p.1 p.2)⁻¹ *
              Gδ i p.1 p.2 * Jδ i p.1 p.2 +
            (-cutN d N p.2 * hat (Real.log (ρδ p.1 p.2 / R p.2) / M) *
              gradient (fun y => Real.log (R y)) p.2 i) * Jδ i p.1 p.2) := by
  obtain ⟨_, _, hcut_cd, _, _, hcut_supp, hcut_cpt, _, _⟩ := cutN_props d
  let B : Set (Euc d) := closedBall 0 (2 * N)
  let w : ℝ → Euc d → ℝ := fun s x => cutN d N x * gTrunc M (Real.log (ρδ s x / R x))
  have hw_cont : ContinuousOn (fun p : ℝ × Euc d => w p.1 p.2 * deriv (fun r => ρδ r p.2) p.1)
      (Icc ε t ×ˢ univ) := by
    have hlog : ContinuousOn (fun p : ℝ × Euc d => Real.log (ρδ p.1 p.2 / R p.2))
        (Icc ε t ×ˢ univ) :=
      Real.continuousOn_log.comp
        (hρδ_cont.continuousOn.div (hR.continuous.comp continuous_snd).continuousOn
          fun p _ => (hR_pos p.2).ne')
        fun p hp => (div_pos (hρδ_pos p.1 hp.1 p.2) (hR_pos p.2)).ne'
    exact (((hcut_cd N hN).continuous.comp continuous_snd).continuousOn.mul
      ((gTrunc_contDiff M).continuous.comp_continuousOn hlog)).mul hρδ_dt_cont.continuousOn
  have hw_prod_int : IntegrableOn
      (fun p : ℝ × Euc d => w p.1 p.2 * deriv (fun r => ρδ r p.2) p.1) (Ioc ε t ×ˢ univ) := by
    obtain ⟨Cw, hCw⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Euc d) (2 * N))
      ).exists_bound_of_continuousOn (hw_cont.mono (prod_mono Subset.rfl (subset_univ _)))
    have hfin : volume (Ioc ε t ×ˢ B) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_closedBall_lt_top).ne
    have hdom : IntegrableOn ((Ioc ε t ×ˢ B).indicator fun _ => max Cw 0) (Ioc ε t ×ˢ univ) :=
      ((integrableOn_const hfin).integrable_indicator
        (measurableSet_Ioc.prod measurableSet_closedBall)).integrableOn
    refine hdom.mono'
      ((hw_cont.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod MeasurableSet.univ))
      ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun p hp => ?_)
    by_cases hx : p.2 ∈ B
    · have hpB : p ∈ Ioc ε t ×ˢ B := ⟨hp.1, hx⟩
      rw [indicator_of_mem hpB]
      exact (hCw p ⟨Ioc_subset_Icc_self hp.1, hx⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem fun h => hx h.2]
      have hc0 : cutN d N p.2 = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hx (hcut_supp N hN hm)
      simp [w, hc0]
  have hlhs_fub : (∫ s in Ioc ε t, ∫ x, w s x * deriv (fun r => ρδ r x) s) =
      (∫ x, cutN d N x * phiTrunc M (ρδ t x) (R x)) -
        ∫ x, cutN d N x * phiTrunc M (ρδ ε x) (R x) := by
    have hswap : (∫ s in Ioc ε t, ∫ x, w s x * deriv (fun r => ρδ r x) s) =
        ∫ x, ∫ s in Ioc ε t, w s x * deriv (fun r => ρδ r x) s := by
      unfold IntegrableOn at hw_prod_int; rw [restrict_slab] at hw_prod_int
      exact integral_integral_swap hw_prod_int
    rw [hswap]
    have hftc : ∀ x, (∫ s in Ioc ε t, w s x * deriv (fun r => ρδ r x) s) =
        cutN d N x * phiTrunc M (ρδ t x) (R x) - cutN d N x * phiTrunc M (ρδ ε x) (R x) := by
      intro x
      simp_rw [w, mul_assoc]
      rw [integral_const_mul, ← mul_sub]
      congr 1
      rw [← intervalIntegral.integral_of_le hεt.le]
      have hd : ∀ s ∈ uIcc ε t,
          HasDerivAt (fun r => phiTrunc M (ρδ r x) (R x))
            (gTrunc M (Real.log (ρδ s x / R x)) * deriv (fun r => ρδ r x) s) s := by
        intro s hs
        rw [uIcc_of_le hεt.le] at hs
        have h1 := (phiTrunc_hasDerivAt M (hρδ_pos s hs x) (hR_pos x)).scomp s (hρδ_dt s x)
        rw [smul_eq_mul, mul_comm] at h1
        exact h1
      have hci : ContinuousOn
          (fun s => gTrunc M (Real.log (ρδ s x / R x)) * deriv (fun r => ρδ r x) s)
          (uIcc ε t) := by
        rw [uIcc_of_le hεt.le]
        have hρx : Continuous (fun s => ρδ s x) :=
          hρδ_cont.comp (continuous_id.prodMk continuous_const)
        exact ((gTrunc_contDiff M).continuous.comp_continuousOn
          (Real.continuousOn_log.comp (hρx.div_const (R x)).continuousOn
            fun s hs => (div_pos (hρδ_pos s hs x) (hR_pos x)).ne')).mul
          (hρδ_dt_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci.intervalIntegrable
    have hphi_int : ∀ τ ∈ Icc ε t,
        Integrable (fun x => cutN d N x * phiTrunc M (ρδ τ x) (R x)) := by
      intro τ hτ
      have hc : Continuous (fun x => cutN d N x * phiTrunc M (ρδ τ x) (R x)) :=
        (hcut_cd N hN).continuous.mul (phiTrunc_comp_continuous hM (hρδ_cd τ).continuous
          hR.continuous (hρδ_pos τ hτ) hR_pos)
      exact hc.integrable_of_hasCompactSupport (hcut_cpt N hN).mul_right
    simp_rw [hftc]
    exact integral_sub (hphi_int t (right_mem_Icc.mpr hεt.le))
      (hphi_int ε (left_mem_Icc.mpr hεt.le))
  rw [← hlhs_fub]
  let rhsFn : Fin d → ℝ → Euc d → ℝ := fun i s x =>
    fderiv ℝ (cutN d N) x (EuclideanSpace.single i 1) *
        gTrunc M (Real.log (ρδ s x / R x)) * Jδ i s x +
      cutN d N x * hat (Real.log (ρδ s x / R x) / M) * (ρδ s x)⁻¹ *
        Gδ i s x * Jδ i s x +
      (-cutN d N x * hat (Real.log (ρδ s x / R x) / M) *
        gradient (fun y => Real.log (R y)) x i) * Jδ i s x
  have hw_fderiv : ∀ s ∈ Icc ε t, ContDiff ℝ 1 (w s) ∧ HasCompactSupport (w s) ∧
      ∀ x (i : Fin d),
        fderiv ℝ (w s) x (EuclideanSpace.single i 1) * Jδ i s x = rhsFn i s x := by
    intro s hs
    have hlog_cd : ContDiff ℝ 1 (fun x => Real.log (ρδ s x / R x)) :=
      ContDiff.log ((hρδ_cd s).div (hR.of_le one_le_top_enat) fun x => (hR_pos x).ne')
        fun x => (div_pos (hρδ_pos s hs x) (hR_pos x)).ne'
    have hg_cd : ContDiff ℝ 1 (fun x => gTrunc M (Real.log (ρδ s x / R x))) :=
      (gTrunc_contDiff M).comp hlog_cd
    have hw_cd : ContDiff ℝ 1 (w s) := ((hcut_cd N hN).of_le one_le_top_enat).mul hg_cd
    refine ⟨hw_cd, (hcut_cpt N hN).mul_right, fun x i => ?_⟩
    let ei : Euc d := EuclideanSpace.single i 1
    have hrp : 0 < ρδ s x := hρδ_pos s hs x
    have hqp : 0 < R x := hR_pos x
    have hdρ : HasFDerivAt (ρδ s) (fderiv ℝ (ρδ s) x) x :=
      ((hρδ_cd s).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hdR : HasFDerivAt R (fderiv ℝ R x) x :=
      (hR.differentiable top_enat_ne_zero).differentiableAt.hasFDerivAt
    have hdlogρ : HasFDerivAt (fun z => Real.log (ρδ s z)) ((ρδ s x)⁻¹ • fderiv ℝ (ρδ s) x) x :=
      hdρ.log hrp.ne'
    have hdlogR : HasFDerivAt (fun z => Real.log (R z)) ((R x)⁻¹ • fderiv ℝ R x) x :=
      hdR.log hqp.ne'
    have hdlog : HasFDerivAt (fun z => Real.log (ρδ s z / R z))
        ((ρδ s x)⁻¹ • fderiv ℝ (ρδ s) x - (R x)⁻¹ • fderiv ℝ R x) x :=
      (hdlogρ.sub hdlogR).congr_of_eventuallyEq
        (((hρδ_cd s).continuous.continuousAt.eventually (Ioi_mem_nhds hrp)).mono fun z hz =>
          Real.log_div hz.ne' (hR_pos z).ne')
    have hdg : HasFDerivAt (fun z => gTrunc M (Real.log (ρδ s z / R z)))
        (hat (Real.log (ρδ s x / R x) / M) •
          ((ρδ s x)⁻¹ • fderiv ℝ (ρδ s) x - (R x)⁻¹ • fderiv ℝ R x)) x := by
      simpa only [Function.comp_def] using
        (gTrunc_hasDerivAt M (Real.log (ρδ s x / R x))).comp_hasFDerivAt x hdlog
    have hdw : HasFDerivAt (w s)
        (cutN d N x • (hat (Real.log (ρδ s x / R x) / M) •
            ((ρδ s x)⁻¹ • fderiv ℝ (ρδ s) x - (R x)⁻¹ • fderiv ℝ R x)) +
          gTrunc M (Real.log (ρδ s x / R x)) • fderiv ℝ (cutN d N) x) x :=
      (((hcut_cd N hN).differentiable top_enat_ne_zero).differentiableAt.hasFDerivAt).mul hdg
    have hgRi : gradient (fun y => Real.log (R y)) x i = (R x)⁻¹ * fderiv ℝ R x ei := by
      rw [gradient_coord i, hdlogR.fderiv, smul_apply, smul_eq_mul]
    rw [hdw.fderiv]
    simp only [add_apply, smul_apply,
      sub_apply, smul_eq_mul, hρδ_dx s x i]
    dsimp only [rhsFn, ei]
    rw [hgRi]
    ring
  have hslice : ∀ s ∈ Ioc ε t,
      (∫ x, w s x * deriv (fun r => ρδ r x) s) =
        -∫ x in B, ∑ i : Fin d, rhsFn i s x := by
    intro s hs
    have hsc : s ∈ Icc ε t := Ioc_subset_Icc_self hs
    obtain ⟨hw_cd, hw_cpt, hw_fd⟩ := hw_fderiv s hsc
    simp_rw [hpde_δ s hsc, Finset.mul_sum]
    have hfi : ∀ i : Fin d,
        Integrable (fun x => w s x * fderiv ℝ (Jδ i s) x (EuclideanSpace.single i 1)) := fun i =>
      (hw_cd.continuous.mul (((hJδ_cd i s).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hw_cpt.mul_right
    have hri : ∀ i : Fin d,
        Integrable (fun x => fderiv ℝ (w s) x (EuclideanSpace.single i 1) * Jδ i s x) := fun i =>
      (((hw_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        (hJδ_cd i s).continuous).integrable_of_hasCompactSupport
        (((hw_cpt.fderiv ℝ).comp_left (g :=
          fun L : Euc d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl).mul_right)
    rw [integral_finsetSum _ fun i _ => hfi i]
    simp_rw [ibp_coord hw_cd hw_cpt (hJδ_cd _ s)]; rw [Finset.sum_neg_distrib, neg_inj]
    simp_rw [hw_fd]
    rw [← integral_finsetSum _ fun i _ => (hri i).congr
      (Eventually.of_forall fun x => hw_fd x i)]
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hnc : x ∉ tsupport (cutN d N) := fun hm => hx (hcut_supp N hN hm)
      have hc0 : cutN d N x = 0 := image_eq_zero_of_notMem_tsupport hnc
      have hfc0 : fderiv ℝ (cutN d N) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hnc (tsupport_fderiv_subset ℝ hm)
      simp [rhsFn, hc0, hfc0]
  have hstep1 : (∫ s in Ioc ε t, ∫ x, w s x * deriv (fun r => ρδ r x) s) =
      -∫ s in Ioc ε t, ∫ x in B, ∑ i : Fin d, rhsFn i s x := by
    rw [setIntegral_congr_fun measurableSet_Ioc hslice, integral_neg]
  rw [hstep1, neg_inj]
  symm
  rw [Measure.volume_eq_prod]
  refine setIntegral_prod (fun p => ∑ i : Fin d, rhsFn i p.1 p.2) ?_
  rw [← Measure.volume_eq_prod]
  refine integrable_finsetSum _ fun i _ => ?_
  have hK : IsCompact (Icc ε t ×ˢ B) := isCompact_Icc.prod (isCompact_closedBall 0 (2 * N))
  have hlog : ContinuousOn (fun p : ℝ × Euc d => Real.log (ρδ p.1 p.2 / R p.2)) (Icc ε t ×ˢ B) :=
    Real.continuousOn_log.comp
      (hρδ_cont.continuousOn.div (hR.continuous.comp continuous_snd).continuousOn
        fun p _ => (hR_pos p.2).ne')
      fun p hp => (div_pos (hρδ_pos p.1 hp.1 p.2) (hR_pos p.2)).ne'
  have hgRi_cont : Continuous (fun y : Euc d => gradient (fun z => Real.log (R z)) y i) := by
    have heq : (fun y : Euc d => gradient (fun z => Real.log (R z)) y i) =
        fun y => (R y)⁻¹ * fderiv ℝ R y (EuclideanSpace.single i 1) := by
      ext y
      have h := congrArg (fun v : Euc d => v i) (gradient_log_eq hR hR_pos y)
      simpa [gradient_coord i] using h
    rw [heq]
    exact (hR.continuous.inv₀ fun y => (hR_pos y).ne').mul
      ((hR.continuous_fderiv top_enat_ne_zero).clm_apply continuous_const)
  have hrc : ContinuousOn (fun p : ℝ × Euc d => rhsFn i p.1 p.2) (Icc ε t ×ˢ B) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact (((((hcut_cd N hN).continuous_fderiv top_enat_ne_zero).clm_apply continuous_const).comp
        continuous_snd).continuousOn.mul
        ((gTrunc_contDiff M).continuous.comp_continuousOn hlog)).mul (hJδ_cont i).continuousOn
    · exact ((((((hcut_cd N hN).continuous.comp continuous_snd).continuousOn.mul
        (hat_cont.comp_continuousOn (hlog.div_const M))).mul
        (hρδ_cont.continuousOn.inv₀ fun p hp => (hρδ_pos p.1 hp.1 p.2).ne')).mul
        (hGδ_cont i).continuousOn)).mul (hJδ_cont i).continuousOn
    · exact (((((hcut_cd N hN).continuous.comp continuous_snd).neg.continuousOn.mul
        (hat_cont.comp_continuousOn (hlog.div_const M))).mul
        (hgRi_cont.comp continuous_snd).continuousOn)).mul (hJδ_cont i).continuousOn
  exact (hrc.integrableOn_compact hK).mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)

private lemma relative_entropy_identity {d : ℕ}
    (ρ : ℝ → Euc d → ℝ) (gradRho : ℝ → Euc d → Euc d)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Euc d → Euc d) (R : Euc d → ℝ)
    (hρ_pos : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hρ_int : ∀ s ≥ 0, Integrable (ρ s) ∧ ∫ x, ρ s x = 1)
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Ici 0 ×ˢ univ))
    (hweak : ∀ᵐ s ∂(volume.restrict (Ioi 0)), OMA.S_mo_396520.IsWeakGrad (ρ s) (gradRho s))
    (hb_cont : Continuous b)
    (h_pde : ∀ T > 0, ∀ φ : ℝ → Euc d → ℝ, OMA.S_mo_396520.IsAdmissibleTest d φ →
      Tendsto
        (fun ε : ℝ =>
          ∫ s in Ioc ε T, ∫ x,
            (deriv (fun r => φ r x) s -
              inner ℝ (Matrix.toEuclideanLin A (OMA.S_mo_396520.gradLog (ρ s) (gradRho s) x) + b x)
                (gradient (φ s) x)) * ρ s x)
        (nhdsWithin 0 (Ioi 0))
        (nhds ((∫ x, φ T x * ρ T x) - ∫ x, φ 0 x * ρ 0 x)))
    (hR : ContDiff ℝ (⊤ : ℕ∞) R) (hR_pos : ∀ x, 0 < R x)
    (hR_int : Integrable R ∧ ∫ x, R x = 1)
    (hb_l2 : ∀ T ≥ 0, IntegrableOn
      (fun p : ℝ × Euc d => ‖b p.2‖ ^ 2 * ρ p.1 p.2) (Ioc 0 T ×ˢ univ))
    (hfisher : ∀ T ≥ 0, IntegrableOn
      (fun p : ℝ × Euc d => ‖gradRho p.1 p.2‖ ^ 2 / ρ p.1 p.2) (Ioc 0 T ×ˢ univ))
    (hlogρ_l2 : ∀ s ≥ 0, Integrable (fun x => |Real.log (ρ s x)| ^ 2 * ρ s x))
    (hlogR_l2 : ∀ s ≥ 0, Integrable (fun x => |Real.log (R x)| ^ 2 * ρ s x))
    (hgradlogR_l2 : ∀ T ≥ 0, IntegrableOn
      (fun p : ℝ × Euc d => ‖gradient (fun y => Real.log (R y)) p.2‖ ^ 2 * ρ p.1 p.2)
      (Ioc 0 T ×ˢ univ))
    (hρ_l1_zero : Tendsto (fun ε : ℝ => ∫ x, |ρ ε x - ρ 0 x|) (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {t : ℝ} (ht : 0 < t) :
    (∫ x, Real.log (ρ t x / R x) * ρ t x) - (∫ x, Real.log (ρ 0 x / R x) * ρ 0 x) =
      -∫ s in Ioc 0 t, ∫ x,
        inner ℝ (Matrix.toEuclideanLin A (OMA.S_mo_396520.gradLog (ρ s) (gradRho s) x) + b x)
          (OMA.S_mo_396520.gradLog (ρ s) (gradRho s) x - gradient (fun y =>
            Real.log (R y)) x) * ρ s x := by
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  let QT : Set (ℝ × Euc d) := Ioc 0 T ×ˢ univ
  have hmQT : MeasurableSet QT := measurableSet_Ioc.prod MeasurableSet.univ
  have hρ_QT := rho_slab_integrable hρ_pos hρ_int hρ_cont (T := T)
  obtain ⟨G, hG_asm, hG_ae, hG_fish⟩ := exists_measurable_weakGrad hT hρ_pos hρ_int hρ_cont
    hweak (hfisher T hT.le)
  obtain ⟨hG_int, hJ_int, hJ_l2, hdiss_int⟩ := slab_flux_diss_integrable A hb_cont hR hR_pos
    hρ_pos hρ_QT hG_asm hG_fish (hb_l2 T hT.le) (hgradlogR_l2 T hT.le)
  let J : ℝ → Euc d → Euc d := fluxVec A b ρ G
  let glogR : Euc d → Euc d := gradient (fun y => Real.log (R y))
  have hglogR_cont : Continuous glogR := by
    have heq : glogR =
        fun y => (R y)⁻¹ • (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ R y) := by
      ext y i
      exact congrArg (fun v : Euc d => v i) (gradient_log_eq hR hR_pos y)
    rw [heq]
    exact (hR.continuous.inv₀ fun y => (hR_pos y).ne').smul
      ((InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hR.continuous_fderiv
        top_enat_ne_zero))
  let dissMaj : ℝ × Euc d → ℝ := fun p => ‖J p.1 p.2‖ * (‖G p.1 p.2‖ / ρ p.1 p.2 + ‖glogR p.2‖)
  let dissFn : ℝ → Euc d → ℝ := fun s x =>
    inner ℝ (J s x) ((ρ s x)⁻¹ • G s x - glogR x)
  have hdiss_le : ∀ s ≥ 0, ∀ x, |dissFn s x| ≤ dissMaj (s, x) := by
    intro s hs x
    have hrp : 0 < ρ s x := hρ_pos s hs x
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le), div_eq_inv_mul]
  have hdiss_asm : ∀ {S : Set (ℝ × Euc d)}, S ⊆ QT →
      AEStronglyMeasurable (Function.uncurry dissFn) (volume.restrict S) := fun hS =>
    continuous_inner.comp_aestronglyMeasurable
      ((hJ_int.aestronglyMeasurable.mono_set hS).prodMk
        (((real_asm_inv (hρ_QT.aestronglyMeasurable.mono_set hS)).smul (hG_asm.mono_set hS)).sub
          (hglogR_cont.comp continuous_snd).aestronglyMeasurable))
  have hlog_ratio_asm : ∀ {S : Set (ℝ × Euc d)}, MeasurableSet S → S ⊆ Ici 0 ×ˢ univ →
      AEStronglyMeasurable (fun p : ℝ × Euc d => Real.log (ρ p.1 p.2 / R p.2))
        (volume.restrict S) := by
    intro S hmS hS
    refine (Real.continuousOn_log.comp
      ((hρ_cont.mono hS).div (hR.continuous.comp continuous_snd).continuousOn
        fun p _ => (hR_pos p.2).ne')
      fun p hp => (div_pos (hρ_pos p.1 (hS hp).1 p.2) (hR_pos p.2)).ne').aestronglyMeasurable hmS
  have hphi_cont : ∀ {M τ : ℝ}, 0 < M → 0 ≤ τ →
      Continuous (fun x => phiTrunc M (ρ τ x) (R x)) := fun {M τ} hM hτ =>
    phiTrunc_comp_continuous hM
      (hρ_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hτ, trivial⟩)
      hR.continuous (hρ_pos τ hτ) hR_pos
  obtain ⟨Cψ, hCψ, hcut_cd, hcut_01, _, hcut_supp, hcut_cpt, hcut_grad, hcut_tend⟩ := cutN_props d
  -- Step 1: Pass k → ∞ in smooth_mollified_identity for fixed M > 0, N > 0, 0 < ε < t.
  have hstep_k : ∀ {M N ε : ℝ}, 0 < M → 0 < N → 0 < ε → ε < t →
      (∫ x, cutN d N x * phiTrunc M (ρ t x) (R x)) -
          (∫ x, cutN d N x * phiTrunc M (ρ ε x) (R x)) =
        -∫ p in Ioc ε t ×ˢ (univ : Set (Euc d)),
          (inner ℝ (J p.1 p.2) (gradient (cutN d N) p.2) *
              gTrunc M (Real.log (ρ p.1 p.2 / R p.2)) +
            cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2) := by
    intro M N ε hM hN hε hεt
    let δs : ℕ → ℝ := fun k => min (ε / 4) (1 / 4) / ((k : ℝ) + 1)
    have hδs_pos : ∀ k, 0 < δs k := fun k =>
      div_pos (lt_min (by positivity) (by norm_num)) (by positivity)
    have hδs_lt : ∀ k, δs k < min (ε / 2) (1 / 2) := fun k => by
      have h1 : δs k ≤ min (ε / 4) (1 / 4) :=
        div_le_self (le_min (by positivity) (by norm_num))
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact h1.trans_lt (lt_min ((min_le_left _ _).trans_lt (by linarith))
        ((min_le_right _ _).trans_lt (by norm_num)))
    have hδs_tend : Tendsto δs atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfρ : Integrable (QT.indicator (Function.uncurry ρ)) :=
      (integrable_indicator_iff hmQT).mpr hρ_QT
    have hfG : ∀ i, Integrable (QT.indicator (fun p => G p.1 p.2 i)) := fun i =>
      (integrable_indicator_iff hmQT).mpr ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp
        hG_int)
    have hfJ : ∀ i, Integrable (QT.indicator (fun p => J p.1 p.2 i)) := fun i =>
      (integrable_indicator_iff hmQT).mpr ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp
        hJ_int)
    let ρk : ℕ → ℝ → Euc d → ℝ := fun k =>
      convTX d (δs k) (QT.indicator (Function.uncurry ρ))
    let Gk : ℕ → Fin d → ℝ → Euc d → ℝ := fun k i =>
      convTX d (δs k) (QT.indicator (fun p => G p.1 p.2 i))
    let Jk : ℕ → Fin d → ℝ → Euc d → ℝ := fun k i =>
      convTX d (δs k) (QT.indicator (fun p => J p.1 p.2 i))
    obtain ⟨hbox_pos, hbox_bd, hbox_loc, hbox_pt⟩ := convTX_box_props hε hεt hρ_pos hρ_cont
    obtain ⟨c₀, C₀, hc₀, hcC, hρk_cC, hρ_cC⟩ := hbox_bd hN
    have hC₀ : 0 < C₀ := hc₀.trans_le hcC
    let B : Set (Euc d) := closedBall 0 (2 * N)
    let S : Set (ℝ × Euc d) := Ioc ε t ×ˢ B
    have hmS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_closedBall
    have hS_sub_K : S ⊆ Icc ε t ×ˢ B := prod_mono Ioc_subset_Icc_self Subset.rfl
    have hid_k : ∀ k : ℕ,
        (∫ x, cutN d N x * phiTrunc M (ρk k t x) (R x)) -
            (∫ x, cutN d N x * phiTrunc M (ρk k ε x) (R x)) =
          -∫ p in S, ∑ i : Fin d,
            (fderiv ℝ (cutN d N) p.2 (EuclideanSpace.single i 1) *
                gTrunc M (Real.log (ρk k p.1 p.2 / R p.2)) * Jk k i p.1 p.2 +
              cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * (ρk k p.1 p.2)⁻¹ *
                Gk k i p.1 p.2 * Jk k i p.1 p.2 +
              (-cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * glogR p.2 i) *
                Jk k i p.1 p.2) := by
      intro k
      have hrρ := convTX_reg (hδs_pos k) hfρ
      exact smooth_mollified_identity hR hR_pos hεt hM hN hrρ.1
        (fun s hs x => hbox_pos (hδs_pos k) (hδs_lt k) s hs x)
        (fun s x => (hrρ.2.1 s x).deriv ▸ hrρ.2.1 s x) hrρ.2.2.1 hrρ.2.2.2.1
        (convTX_fderiv_rho (hδs_pos k) hρ_QT hG_int (hG_ae.mono fun _ h => h.2))
        (fun i => (convTX_reg (hδs_pos k) (hfG i)).1)
        (fun i => (convTX_reg (hδs_pos k) (hfJ i)).1)
        (fun i => (convTX_reg (hδs_pos k) (hfJ i)).2.2.2.1)
        (fun s hs x => convTX_pde hε (hδs_pos k) (hδs_lt k) hρ_pos hρ_QT hJ_int
          (hG_ae.mono fun _ h => h.1) h_pde hs x)
    have hlhs_tau : ∀ τ ∈ Icc ε t,
        Tendsto (fun k => ∫ x, cutN d N x * phiTrunc M (ρk k τ x) (R x)) atTop
          (nhds (∫ x, cutN d N x * phiTrunc M (ρ τ x) (R x))) := by
      intro τ hτ
      let dom : Euc d → ℝ := B.indicator fun x => M * (C₀ + R x)
      have hdom : Integrable dom :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (((integrableOn_const (hs := measure_closedBall_lt_top.ne)).add
            hR_int.1.integrableOn).const_mul M)
      refine tendsto_integral_filter_of_dominated_convergence dom
        (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k =>
          Eventually.of_forall fun x => ?_) hdom (Eventually.of_forall fun x => ?_)
      · exact ((hcut_cd N hN).continuous.mul (phiTrunc_comp_continuous hM
          ((convTX_reg (hδs_pos k) hfρ).2.2.2.1 τ).continuous hR.continuous
          (hbox_pos (hδs_pos k) (hδs_lt k) τ hτ) hR_pos)).aestronglyMeasurable
      · dsimp only [dom]
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (hcut_01 N hN x).1,
            Real.norm_eq_abs]
          have hpos_k := hbox_pos (hδs_pos k) (hδs_lt k) τ hτ x
          have hhi_k := (hρk_cC (hδs_pos k) (hδs_lt k) (τ, x) ⟨hτ, hx⟩).2
          refine (mul_le_of_le_one_left (abs_nonneg _) (hcut_01 N hN x).2).trans ?_
          refine (abs_phiTrunc_le hM hpos_k (hR_pos x)).trans
            (mul_le_mul_of_nonneg_left ?_ hM.le)
          rw [abs_le]; constructor <;> linarith [hR_pos x]
        · rw [indicator_of_notMem hx]
          have hc0 : cutN d N x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => hx (hcut_supp N hN hm)
          simp [hc0]
      · have hpt := hbox_pt hδs_pos hδs_lt hδs_tend τ hτ x
        refine Tendsto.const_mul (cutN d N x) ?_
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
          (by simpa using ((hpt.sub_const (ρ τ x)).abs).const_mul M)
        rw [Real.norm_eq_abs]
        exact phiTrunc_lipschitz hM (hbox_pos (hδs_pos k) (hδs_lt k) τ hτ x)
          (hρ_pos τ (hε.le.trans hτ.1) x) (hR_pos x)
    -- L^2 convergence of Gk and Jk on S:
    let Q' : Set (ℝ × Euc d) := Ioc (ε / 2) T ×ˢ closedBall 0 (2 * N + 1)
    have hS_sub_Q' : S ⊆ Q' := prod_mono
      (Ioc_subset_Ioc (by linarith) (by linarith))
      (closedBall_subset_closedBall (by linarith))
    have hl2_conv : ∀ (V : ℝ → Euc d → Euc d),
        AEStronglyMeasurable (Function.uncurry V) (volume.restrict QT) →
        IntegrableOn (fun p : ℝ × Euc d => ‖V p.1 p.2‖ ^ 2 / ρ p.1 p.2) QT →
        ∀ i : Fin d,
          (∀ k, MemLp (fun p : ℝ × Euc d =>
              convTX d (δs k) (QT.indicator (fun q => V q.1 q.2 i)) p.1 p.2) 2
            (volume.restrict S)) ∧
          MemLp (fun p : ℝ × Euc d => V p.1 p.2 i) 2 (volume.restrict S) ∧
          Tendsto (fun k => ∫ p in S,
            (convTX d (δs k) (QT.indicator (fun q => V q.1 q.2 i)) p.1 p.2 - V p.1 p.2 i) ^ 2)
            atTop (nhds 0) := by
      intro V hVm hVl2 i
      have hlp_Q' : MemLp (Q'.indicator (fun p => V p.1 p.2 i)) 2 volume :=
        local_indicator_memLp_two (half_pos hε) hC₀.le
          (fun p hp => (hρ_cC p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩).2) hρ_pos hVm hVl2 i
      have hlp_S' : MemLp (fun p : ℝ × Euc d => V p.1 p.2 i) 2 (volume.restrict S) :=
        (hlp_Q'.restrict S).ae_eq ((ae_restrict_mem hmS).mono fun p hp =>
          indicator_of_mem (hS_sub_Q' hp) (f := fun q : ℝ × Euc d => V q.1 q.2 i))
      have hklp : ∀ k, MemLp (fun p : ℝ × Euc d =>
          convTX d (δs k) (QT.indicator (fun q => V q.1 q.2 i)) p.1 p.2) 2
          (volume.restrict S) := by
        intro k
        have hVi : Integrable (QT.indicator (fun q => V q.1 q.2 i)) :=
          (integrable_indicator_iff hmQT).mpr ((EuclideanSpace.proj i : Euc d →L[ℝ]
            ℝ).integrable_comp
            ((hVl2.add hρ_QT).mono' hVm ((ae_restrict_mem hmQT).mono fun p hp => by
              have hrp := hρ_pos p.1 hp.1.1.le p.2
              change ‖V p.1 p.2‖ ≤ ‖V p.1 p.2‖ ^ 2 / ρ p.1 p.2 + ρ p.1 p.2; rw [←
                sub_le_iff_le_add, le_div_iff₀ hrp]
              nlinarith [sq_nonneg (‖V p.1 p.2‖ - ρ p.1 p.2), norm_nonneg (V p.1 p.2)])))
        have hc := (convTX_reg (hδs_pos k) hVi).1
        obtain ⟨Cv, hCv⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Euc d) (2 * N))
          ).exists_bound_of_continuousOn hc.continuousOn
        have _ : Fact (volume S < ⊤) := ⟨by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_closedBall_lt_top⟩
        exact MemLp.of_bound hc.aestronglyMeasurable Cv
          ((ae_restrict_mem hmS).mono fun p hp => hCv p (hS_sub_K hp))
      have hlp_Q'p : MemLp (Q'.indicator (fun p => V p.1 p.2 i)) 2
          ((volume : Measure ℝ).prod (volume : Measure (Euc d))) := by
        rwa [← Measure.volume_eq_prod]
      have ht_full := kernel_conv_l2_tendsto ((volume : Measure ℝ).prod (volume : Measure (Euc d)))
        hδs_tend
        (fun k => (molTX_props d (hδs_pos k)).1.continuous)
        (fun k => (molTX_props d (hδs_pos k)).2.2.1)
        (fun k => (molTX_props d (hδs_pos k)).2.1)
        (fun k => by rw [← Measure.volume_eq_prod]; exact (molTX_props d (hδs_pos k)).2.2.2.2)
        hlp_Q'p
      simp_rw [← Measure.volume_eq_prod] at ht_full
      refine ⟨hklp, hlp_S', squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
        (fun k => ?_) ht_full⟩
      have heq : (∫ p in S,
          (convTX d (δs k) (QT.indicator (fun q => V q.1 q.2 i)) p.1 p.2 - V p.1 p.2 i) ^ 2) =
          ∫ p in S, ((∫ q, molTX d (δs k) (p - q) * Q'.indicator (fun r => V r.1 r.2 i) q) -
            Q'.indicator (fun r => V r.1 r.2 i) p) ^ 2 := by
        refine setIntegral_congr_fun hmS fun p hp => ?_
        have hloc := hbox_loc (hδs_pos k) (hδs_lt k) (fun r => V r.1 r.2 i) p (hS_sub_K hp)
        rw [hloc, indicator_of_mem (hS_sub_Q' hp)]
        rfl
      rw [heq]
      have hq2 : Integrable (fun p => (Q'.indicator (fun r => V r.1 r.2 i) p) ^ 2) :=
        (hlp_Q'.integrable_mul hlp_Q').congr (Eventually.of_forall fun _ => (sq _).symm)
      obtain ⟨hkq2, _⟩ := kernel_conv_l2_le ((volume : Measure ℝ).prod (volume : Measure (Euc d)))
        (molTX_props d (hδs_pos k)).1.continuous
        (molTX_props d (hδs_pos k)).2.2.2.1 (molTX_props d (hδs_pos k)).2.1
        (by rw [← Measure.volume_eq_prod]; exact (molTX_props d (hδs_pos k)).2.2.2.2)
        (by rwa [← Measure.volume_eq_prod]) hlp_Q'p.aestronglyMeasurable
      simp_rw [← Measure.volume_eq_prod] at hkq2
      have hdif2 : Integrable (fun p =>
          ((∫ q, molTX d (δs k) (p - q) * Q'.indicator (fun r => V r.1 r.2 i) q) -
            Q'.indicator (fun r => V r.1 r.2 i) p) ^ 2) :=
        ((hkq2.add hq2).const_mul 2).mono'
          (by
              let μp : Measure (ℝ × Euc d) := (volume : Measure ℝ).prod volume
              have hmp := measurePreserving_sub_prod μp μp
              have hp_asm : AEStronglyMeasurable
                  (fun r : (ℝ × Euc d) × (ℝ × Euc d) =>
                    molTX d (δs k) r.2 * Q'.indicator (fun z => V z.1 z.2 i) (r.1 - r.2))
                  (μp.prod μp) :=
                ((molTX_props d (hδs_pos k)).1.continuous.comp continuous_snd
                  ).aestronglyMeasurable.mul
                  (hlp_Q'p.aestronglyMeasurable.comp_quasiMeasurePreserving
                    (Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving))
              have hc_asm : AEStronglyMeasurable
                  (fun p => ∫ q, molTX d (δs k) (p - q) * Q'.indicator (fun r => V r.1 r.2 i) q)
                  volume := by
                have h1 := hp_asm.integral_prod_right'.congr (Eventually.of_forall fun p =>
                  (conv_eq_swap μp (molTX d (δs k)) _ p).symm)
                simpa only [μp, ← Measure.volume_eq_prod] using h1
              exact (hc_asm.sub hlp_Q'.aestronglyMeasurable).pow 2)
          (Eventually.of_forall fun p => by
            set u := ∫ q, molTX d (δs k) (p - q) * Q'.indicator (fun r => V r.1 r.2 i) q
            set v := Q'.indicator (fun r => V r.1 r.2 i) p
            change ‖(u - v) ^ 2‖ ≤ 2 * (u ^ 2 + v ^ 2)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [sq_nonneg (u + v)])
      exact setIntegral_le_integral hdif2 (Eventually.of_forall fun _ => sq_nonneg _)
    have h1_lp : MemLp (fun _ : ℝ × Euc d => (1 : ℝ)) 2 (volume.restrict S) := by
      have _ : Fact (volume S < ⊤) := ⟨by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_closedBall_lt_top⟩
      exact memLp_const (1 : ℝ)
    have h1_tend : Tendsto (fun _ : ℕ => ∫ _ in S, ((1 : ℝ) - 1) ^ 2) atTop (nhds 0) := by
      simp
    obtain ⟨CgR, hCgR⟩ := (isCompact_closedBall (0 : Euc d) (2 * N)).exists_bound_of_continuousOn
      hglogR_cont.continuousOn
    have hlogk_cont : ∀ k, ContinuousOn
        (fun p : ℝ × Euc d => Real.log (ρk k p.1 p.2 / R p.2)) (Icc ε t ×ˢ B) := fun k =>
      Real.continuousOn_log.comp
        (((convTX_reg (hδs_pos k) hfρ).1).continuousOn.div
          (hR.continuous.comp continuous_snd).continuousOn fun p _ => (hR_pos p.2).ne')
        fun p hp => (div_pos (hbox_pos (hδs_pos k) (hδs_lt k) p.1 hp.1 p.2) (hR_pos p.2)).ne'
    have hlogk_pt : ∀ p ∈ S,
        Tendsto (fun k => Real.log (ρk k p.1 p.2 / R p.2)) atTop
          (nhds (Real.log (ρ p.1 p.2 / R p.2))) := fun p hp =>
      (Real.continuousAt_log (div_pos (hρ_pos p.1 (hε.trans hp.1.1).le p.2) (hR_pos p.2)).ne'
        ).tendsto.comp ((hbox_pt hδs_pos hδs_lt hδs_tend p.1 (Ioc_subset_Icc_self hp.1) p.2
          ).div_const (R p.2))
    have hrhs_i : ∀ i : Fin d,
        Tendsto (fun k => ∫ p in S,
          (fderiv ℝ (cutN d N) p.2 (EuclideanSpace.single i 1) *
              gTrunc M (Real.log (ρk k p.1 p.2 / R p.2)) * Jk k i p.1 p.2 +
            cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * (ρk k p.1 p.2)⁻¹ *
              Gk k i p.1 p.2 * Jk k i p.1 p.2 +
            (-cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * glogR p.2 i) *
              Jk k i p.1 p.2)) atTop
          (nhds (∫ p in S,
            (fderiv ℝ (cutN d N) p.2 (EuclideanSpace.single i 1) *
                gTrunc M (Real.log (ρ p.1 p.2 / R p.2)) * J p.1 p.2 i +
              cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * (ρ p.1 p.2)⁻¹ *
                G p.1 p.2 i * J p.1 p.2 i +
              (-cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * glogR p.2 i) *
                J p.1 p.2 i))) := by
      intro i
      obtain ⟨hGk_lp, hG_lp, hGk_t⟩ := hl2_conv G hG_asm hG_fish i
      obtain ⟨hJk_lp, hJ_lp, hJk_t⟩ := hl2_conv J hJ_int.aestronglyMeasurable hJ_l2 i
      let ei : Euc d := EuclideanSpace.single i 1
      have htA := tendsto_setIntegral_bdd_l2_l2 (μ := volume) hmS
        (Ca := (Cψ / N) * M) (mul_nonneg (div_nonneg hCψ hN.le) hM.le)
        (fun k => ((((((hcut_cd N hN).continuous_fderiv top_enat_ne_zero).clm_apply
          continuous_const).comp
          continuous_snd).continuousOn.mul ((gTrunc_contDiff M).continuous.comp_continuousOn
            (hlogk_cont k))).mono hS_sub_K).aestronglyMeasurable hmS)
        (fun _ p _ => by
          change |fderiv ℝ (cutN d N) p.2 ei * gTrunc M (Real.log (ρk _ p.1 p.2 / R p.2))| ≤ _
          rw [abs_mul, ← gradient_coord i]
          exact mul_le_mul ((euc_coord_abs_le _ i).trans (hcut_grad N hN p.2))
            (abs_gTrunc_le_bound hM _) (abs_nonneg _) (div_nonneg hCψ hN.le))
        (fun p hp => (((gTrunc_contDiff M).continuous.continuousAt.tendsto.comp
          (hlogk_pt p hp)).const_mul _))
        hJk_lp hJ_lp hJk_t (fun _ => h1_lp) h1_lp h1_tend
      simp only [mul_one] at htA
      have htB := tendsto_setIntegral_bdd_l2_l2 (μ := volume) hmS
        (Ca := c₀⁻¹) (inv_nonneg.mpr hc₀.le)
        (fun k => (((((hcut_cd N hN).continuous.comp continuous_snd).continuousOn.mul
          (hat_cont.comp_continuousOn ((hlogk_cont k).div_const M))).mul
          (((convTX_reg (hδs_pos k) hfρ).1).continuousOn.inv₀ fun p hp =>
            (hbox_pos (hδs_pos k) (hδs_lt k) p.1 hp.1 p.2).ne')).mono hS_sub_K
          ).aestronglyMeasurable hmS)
        (fun k p hp => by
          have hlo := (hρk_cC (hδs_pos k) (hδs_lt k) p (hS_sub_K hp)).1
          change |cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * (ρk k p.1 p.2)⁻¹| ≤ _
          rw [abs_mul, abs_mul, abs_of_nonneg (hcut_01 N hN p.2).1,
            abs_of_nonneg (hat_nonneg _), abs_of_nonneg (inv_nonneg.mpr (hc₀.trans_le hlo).le)]
          calc cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * (ρk k p.1 p.2)⁻¹
              ≤ 1 * (ρk k p.1 p.2)⁻¹ := mul_le_mul_of_nonneg_right
                (mul_le_one₀ (hcut_01 N hN p.2).2 (hat_nonneg _) (hat_le_one _))
                (inv_nonneg.mpr (hc₀.trans_le hlo).le)
            _ ≤ c₀⁻¹ := by rw [one_mul]; exact inv_anti₀ hc₀ hlo)
        (fun p hp => ((hat_cont.continuousAt.tendsto.comp
          ((hlogk_pt p hp).div_const M)).const_mul (cutN d N p.2)).mul
          ((hbox_pt hδs_pos hδs_lt hδs_tend p.1 (Ioc_subset_Icc_self hp.1) p.2).inv₀
            (hρ_pos p.1 (hε.trans hp.1.1).le p.2).ne'))
        hGk_lp hG_lp hGk_t hJk_lp hJ_lp hJk_t
      have htC := tendsto_setIntegral_bdd_l2_l2 (μ := volume) hmS
        (Ca := max CgR 0) (le_max_right _ _)
        (fun k => (((((hcut_cd N hN).continuous.comp continuous_snd).neg.continuousOn.mul
          (hat_cont.comp_continuousOn ((hlogk_cont k).div_const M))).mul
          (((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.comp hglogR_cont).comp
            continuous_snd).continuousOn).mono hS_sub_K).aestronglyMeasurable hmS)
        (fun k p hp => by
          change |(-cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * glogR p.2 i)| ≤ _
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (hcut_01 N hN p.2).1,
            abs_of_nonneg (hat_nonneg _)]
          calc cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * |glogR p.2 i|
              ≤ 1 * |glogR p.2 i| := mul_le_mul_of_nonneg_right
                (mul_le_one₀ (hcut_01 N hN p.2).2 (hat_nonneg _) (hat_le_one _)) (abs_nonneg _)
            _ ≤ max CgR 0 := by
                rw [one_mul]
                exact ((euc_coord_abs_le _ i).trans (hCgR p.2 hp.2)).trans (le_max_left _ _))
        (fun p hp => ((hat_cont.continuousAt.tendsto.comp
          ((hlogk_pt p hp).div_const M)).const_mul (-cutN d N p.2)).mul_const (glogR p.2 i))
        hJk_lp hJ_lp hJk_t (fun _ => h1_lp) h1_lp h1_tend
      simp only [mul_one] at htC
      have hint_lim : ∀ (f1 f2 f3 : ℝ × Euc d → ℝ),
          IntegrableOn f1 S → IntegrableOn f2 S → IntegrableOn f3 S →
          (∫ p in S, f1 p) + (∫ p in S, f2 p) + (∫ p in S, f3 p) =
            ∫ p in S, (f1 p + f2 p + f3 p) := fun f1 f2 f3 h1 h2 h3 => by
        have h12 : IntegrableOn (fun p => f1 p + f2 p) S := h1.add h2
        exact ((integral_add h12 h3).trans (congrArg (· + ∫ p in S,
          f3 p) (integral_add h1 h2))).symm
      have hJ1 : IntegrableOn (fun p : ℝ × Euc d => J p.1 p.2 i) S :=
        (hJ_lp.integrable_mul h1_lp).congr (Eventually.of_forall fun p => mul_one _)
      have hGJ : IntegrableOn (fun p : ℝ × Euc d => G p.1 p.2 i * J p.1 p.2 i) S :=
        hG_lp.integrable_mul hJ_lp
      have hlogS := hlog_ratio_asm hmS fun p hp => ⟨(hε.trans hp.1.1).le, trivial⟩
      have hiA : IntegrableOn (fun p : ℝ × Euc d =>
          fderiv ℝ (cutN d N) p.2 ei * gTrunc M (Real.log (ρ p.1 p.2 / R p.2)) * J p.1 p.2 i) S :=
        (hJ1.norm.const_mul ((Cψ / N) * M)).mono'
          (((((((hcut_cd N hN).continuous_fderiv top_enat_ne_zero).clm_apply continuous_const).comp
            continuous_snd).aestronglyMeasurable).mul
            ((gTrunc_contDiff M).continuous.comp_aestronglyMeasurable hlogS)).mul
            hJ1.aestronglyMeasurable)
          ((ae_restrict_mem hmS).mono fun p _ => by
            dsimp only; rw [norm_mul, Real.norm_eq_abs, abs_mul, ← gradient_coord i]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul ((euc_coord_abs_le _ i).trans (hcut_grad N hN p.2))
                (abs_gTrunc_le_bound hM _) (abs_nonneg _) (div_nonneg hCψ hN.le)) (norm_nonneg _))
      have hiB : IntegrableOn (fun p : ℝ × Euc d =>
          cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * (ρ p.1 p.2)⁻¹ *
            G p.1 p.2 i * J p.1 p.2 i) S :=
        (hGJ.norm.const_mul c₀⁻¹).mono'
          (((((((hcut_cd N hN).continuous.comp continuous_snd).aestronglyMeasurable).mul
            (hat_cont.comp_aestronglyMeasurable ((continuous_id.div_const
              (M)).comp_aestronglyMeasurable hlogS))).mul
            (real_asm_inv (hρ_QT.aestronglyMeasurable.mono_set (show S ⊆ QT from fun p hp =>
              ⟨⟨hε.trans hp.1.1, hp.1.2.trans (by linarith)⟩, trivial⟩)))).mul
            hG_lp.aestronglyMeasurable).mul hJ_lp.aestronglyMeasurable)
          ((ae_restrict_mem hmS).mono fun p hp => by
            have hlo := (hρ_cC p ⟨Ioc_subset_Icc_self (hS_sub_Q' hp).1, (hS_sub_Q' hp).2⟩).1
            dsimp only; rw [mul_assoc (_ * _ * _), norm_mul, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (hcut_01 N hN p.2).1, abs_of_nonneg (hat_nonneg _),
              abs_of_nonneg (inv_nonneg.mpr (hc₀.trans_le hlo).le)]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_of_le_one_left (inv_nonneg.mpr (hc₀.trans_le hlo).le)
                (mul_le_one₀ (hcut_01 N hN p.2).2 (hat_nonneg _) (hat_le_one _))).trans
                (inv_anti₀ hc₀ hlo)) (norm_nonneg _))
      have hiC : IntegrableOn (fun p : ℝ × Euc d =>
          (-cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * glogR p.2 i) *
            J p.1 p.2 i) S :=
        (hJ1.norm.const_mul (max CgR 0)).mono'
          (((((((hcut_cd N hN).continuous.comp continuous_snd).neg.aestronglyMeasurable).mul
            (hat_cont.comp_aestronglyMeasurable ((continuous_id.div_const
              (M)).comp_aestronglyMeasurable hlogS))).mul
            (((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.comp hglogR_cont).comp
              continuous_snd).aestronglyMeasurable)).mul hJ1.aestronglyMeasurable)
          ((ae_restrict_mem hmS).mono fun p hp => by
            dsimp only; rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
              abs_of_nonneg (hcut_01 N hN p.2).1, abs_of_nonneg (hat_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_of_le_one_left (abs_nonneg _)
                (mul_le_one₀ (hcut_01 N hN p.2).2 (hat_nonneg _) (hat_le_one _))).trans
                (((euc_coord_abs_le _ i).trans (hCgR p.2 hp.2)).trans (le_max_left _ _)))
              (norm_nonneg _))
      have htot := ((htA.add htB).add htC).congr fun k => by
        have hK : IsCompact (Icc ε t ×ˢ B) := isCompact_Icc.prod (isCompact_closedBall 0 (2 * N))
        have hkA : IntegrableOn (fun p : ℝ × Euc d =>
            fderiv ℝ (cutN d N) p.2 ei * gTrunc M (Real.log (ρk k p.1 p.2 / R p.2)) *
              Jk k i p.1 p.2) S :=
          (((((((hcut_cd N hN).continuous_fderiv top_enat_ne_zero).clm_apply continuous_const).comp
            continuous_snd).continuousOn.mul ((gTrunc_contDiff M).continuous.comp_continuousOn
              (hlogk_cont k))).mul (convTX_reg (hδs_pos k) (hfJ i)).1.continuousOn
            ).integrableOn_compact hK).mono_set hS_sub_K
        have hkB : IntegrableOn (fun p : ℝ × Euc d =>
            cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * (ρk k p.1 p.2)⁻¹ *
              Gk k i p.1 p.2 * Jk k i p.1 p.2) S :=
          (((((((hcut_cd N hN).continuous.comp continuous_snd).continuousOn.mul
            (hat_cont.comp_continuousOn ((hlogk_cont k).div_const M))).mul
            ((convTX_reg (hδs_pos k) hfρ).1.continuousOn.inv₀ fun p hp =>
              (hbox_pos (hδs_pos k) (hδs_lt k) p.1 hp.1 p.2).ne')).mul
            (convTX_reg (hδs_pos k) (hfG i)).1.continuousOn).mul
            (convTX_reg (hδs_pos k) (hfJ i)).1.continuousOn).integrableOn_compact hK
            ).mono_set hS_sub_K
        have hkC : IntegrableOn (fun p : ℝ × Euc d =>
            (-cutN d N p.2 * hat (Real.log (ρk k p.1 p.2 / R p.2) / M) * glogR p.2 i) *
              Jk k i p.1 p.2) S :=
          ((((((hcut_cd N hN).continuous.comp continuous_snd).neg.continuousOn.mul
            (hat_cont.comp_continuousOn ((hlogk_cont k).div_const M))).mul
            (((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.comp hglogR_cont).comp
              continuous_snd).continuousOn).mul
            (convTX_reg (hδs_pos k) (hfJ i)).1.continuousOn).integrableOn_compact hK
            ).mono_set hS_sub_K
        exact hint_lim _ _ _ hkA hkB hkC
      have hlim_eq := hint_lim _ _ _ hiA hiB hiC
      exact hlim_eq ▸ htot
    have hrhs_sum := (tendsto_finsetSum Finset.univ fun i _ => hrhs_i i).neg
    have hlhs_t := (hlhs_tau t (right_mem_Icc.mpr hεt.le)).sub
      (hlhs_tau ε (left_mem_Icc.mpr hεt.le))
    have heq_lim : (∫ x, cutN d N x * phiTrunc M (ρ t x) (R x)) -
        (∫ x, cutN d N x * phiTrunc M (ρ ε x) (R x)) =
        -∑ i : Fin d, ∫ p in S,
          (fderiv ℝ (cutN d N) p.2 (EuclideanSpace.single i 1) *
              gTrunc M (Real.log (ρ p.1 p.2 / R p.2)) * J p.1 p.2 i +
            cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * (ρ p.1 p.2)⁻¹ *
              G p.1 p.2 i * J p.1 p.2 i +
            (-cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * glogR p.2 i) *
              J p.1 p.2 i) := by
      refine tendsto_nhds_unique hlhs_t (hrhs_sum.congr fun k => ?_)
      rw [hid_k k, neg_inj, ← integral_finsetSum]
      intro i _
      have hK : IsCompact (Icc ε t ×ˢ B) := isCompact_Icc.prod (isCompact_closedBall 0 (2 * N))
      refine (ContinuousOn.integrableOn_compact hK ?_).mono_set hS_sub_K
      exact (((((((hcut_cd N hN).continuous_fderiv top_enat_ne_zero).clm_apply
        continuous_const).comp
        continuous_snd).continuousOn.mul ((gTrunc_contDiff M).continuous.comp_continuousOn
          (hlogk_cont k))).mul (convTX_reg (hδs_pos k) (hfJ i)).1.continuousOn).add
        ((((((hcut_cd N hN).continuous.comp continuous_snd).continuousOn.mul
          (hat_cont.comp_continuousOn ((hlogk_cont k).div_const M))).mul
          ((convTX_reg (hδs_pos k) hfρ).1.continuousOn.inv₀ fun p hp =>
            (hbox_pos (hδs_pos k) (hδs_lt k) p.1 hp.1 p.2).ne')).mul
          (convTX_reg (hδs_pos k) (hfG i)).1.continuousOn).mul
          (convTX_reg (hδs_pos k) (hfJ i)).1.continuousOn)).add
        (((((hcut_cd N hN).continuous.comp continuous_snd).neg.continuousOn.mul
          (hat_cont.comp_continuousOn ((hlogk_cont k).div_const M))).mul
          (((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.comp hglogR_cont).comp
            continuous_snd).continuousOn).mul
          (convTX_reg (hδs_pos k) (hfJ i)).1.continuousOn)
    rw [heq_lim, neg_inj]
    have hsum_in : (∑ i : Fin d, ∫ p in S,
        (fderiv ℝ (cutN d N) p.2 (EuclideanSpace.single i 1) *
            gTrunc M (Real.log (ρ p.1 p.2 / R p.2)) * J p.1 p.2 i +
          cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * (ρ p.1 p.2)⁻¹ *
            G p.1 p.2 i * J p.1 p.2 i +
          (-cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * glogR p.2 i) *
            J p.1 p.2 i)) =
        ∫ p in S, (inner ℝ (J p.1 p.2) (gradient (cutN d N) p.2) *
            gTrunc M (Real.log (ρ p.1 p.2 / R p.2)) +
          cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2) := by
      rw [← integral_finsetSum]
      · refine setIntegral_congr_fun hmS fun p _ => ?_
        dsimp only [dissFn]
        rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [RCLike.inner_apply, RCLike.conj_to_real, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, gradient_coord i]
        ring
      · intro i _
        obtain ⟨_, hG_lp, _⟩ := hl2_conv G hG_asm hG_fish i
        obtain ⟨_, hJ_lp, _⟩ := hl2_conv J hJ_int.aestronglyMeasurable hJ_l2 i
        have hJ1 : IntegrableOn (fun p : ℝ × Euc d => J p.1 p.2 i) S :=
          (hJ_lp.integrable_mul h1_lp).congr (Eventually.of_forall fun _ => mul_one _)
        have hGJ : IntegrableOn (fun p : ℝ × Euc d => G p.1 p.2 i * J p.1 p.2 i) S :=
          hG_lp.integrable_mul hJ_lp
        have hlogS := hlog_ratio_asm hmS fun p hp => ⟨(hε.trans hp.1.1).le, trivial⟩
        refine ((hJ1.norm.const_mul ((Cψ / N) * M + max CgR 0)).add
          (hGJ.norm.const_mul c₀⁻¹)).mono'
          (((((((((hcut_cd N hN).continuous_fderiv top_enat_ne_zero).clm_apply
            continuous_const).comp
            continuous_snd).aestronglyMeasurable).mul
            ((gTrunc_contDiff M).continuous.comp_aestronglyMeasurable hlogS)).mul
            hJ1.aestronglyMeasurable).add
            (((((((hcut_cd N hN).continuous.comp continuous_snd).aestronglyMeasurable).mul
              (hat_cont.comp_aestronglyMeasurable ((continuous_id.div_const
                (M)).comp_aestronglyMeasurable hlogS))).mul
              (real_asm_inv (hρ_QT.aestronglyMeasurable.mono_set (show S ⊆ QT from fun p hp =>
                ⟨⟨hε.trans hp.1.1, hp.1.2.trans (by linarith)⟩, trivial⟩)))).mul
              hG_lp.aestronglyMeasurable).mul hJ_lp.aestronglyMeasurable)).add
            ((((((hcut_cd N hN).continuous.comp continuous_snd).neg.aestronglyMeasurable).mul
              (hat_cont.comp_aestronglyMeasurable ((continuous_id.div_const
                (M)).comp_aestronglyMeasurable hlogS))).mul
              (((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.comp hglogR_cont).comp
                continuous_snd).aestronglyMeasurable).mul hJ1.aestronglyMeasurable))
          ((ae_restrict_mem hmS).mono fun p hp => by
            have hlo := (hρ_cC p ⟨Ioc_subset_Icc_self (hS_sub_Q' hp).1, (hS_sub_Q' hp).2⟩).1
            have h1 : ‖fderiv ℝ (cutN d N) p.2 (EuclideanSpace.single i 1) *
                gTrunc M (Real.log (ρ p.1 p.2 / R p.2)) * J p.1 p.2 i‖ ≤
                (Cψ / N) * M * ‖J p.1 p.2 i‖ := by
              rw [norm_mul, Real.norm_eq_abs, abs_mul, ← gradient_coord i]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul ((euc_coord_abs_le _ i).trans (hcut_grad N hN p.2))
                  (abs_gTrunc_le_bound hM _) (abs_nonneg _) (div_nonneg hCψ hN.le)) (norm_nonneg _)
            have h2 : ‖cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * (ρ p.1 p.2)⁻¹ *
                G p.1 p.2 i * J p.1 p.2 i‖ ≤ c₀⁻¹ * ‖G p.1 p.2 i * J p.1 p.2 i‖ := by
              rw [mul_assoc (_ * _ * _), norm_mul, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (hcut_01 N hN p.2).1, abs_of_nonneg (hat_nonneg _),
                abs_of_nonneg (inv_nonneg.mpr (hc₀.trans_le hlo).le)]
              exact mul_le_mul_of_nonneg_right
                ((mul_le_of_le_one_left (inv_nonneg.mpr (hc₀.trans_le hlo).le)
                  (mul_le_one₀ (hcut_01 N hN p.2).2 (hat_nonneg _) (hat_le_one _))).trans
                  (inv_anti₀ hc₀ hlo)) (norm_nonneg _)
            have h3 : ‖(-cutN d N p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * glogR p.2 i) *
                J p.1 p.2 i‖ ≤ max CgR 0 * ‖J p.1 p.2 i‖ := by
              rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
                abs_of_nonneg (hcut_01 N hN p.2).1, abs_of_nonneg (hat_nonneg _)]
              exact mul_le_mul_of_nonneg_right
                ((mul_le_of_le_one_left (abs_nonneg _)
                  (mul_le_one₀ (hcut_01 N hN p.2).2 (hat_nonneg _) (hat_le_one _))).trans
                  (((euc_coord_abs_le _ i).trans (hCgR p.2 hp.2)).trans (le_max_left _ _)))
                (norm_nonneg _)
            refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
            change _ ≤ (Cψ / N * M + max CgR 0) * ‖J p.1 p.2 i‖ +
              c₀⁻¹ * ‖G p.1 p.2 i * J p.1 p.2 i‖
            linarith [h1, h2, h3, add_mul (Cψ / N * M) (max CgR 0) ‖J p.1 p.2 i‖])
    rw [hsum_in, ← integral_indicator hmS,
      ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hs : p.1 ∈ Ioc ε t
    · by_cases hx : p.2 ∈ B
      · rw [indicator_of_mem (show p ∈ S from ⟨hs, hx⟩),
        indicator_of_mem (show p ∈ Ioc ε t ×ˢ (univ : Set (Euc d)) from ⟨hs, trivial⟩)]
      · rw [indicator_of_notMem (fun h : p ∈ S =>
        hx h.2), indicator_of_mem (show p ∈ Ioc ε t ×ˢ (univ : Set (Euc d)) from ⟨hs, trivial⟩)]
        have hnc : p.2 ∉ tsupport (cutN d N) := fun hm => hx (hcut_supp N hN hm)
        have hc0 : cutN d N p.2 = 0 := image_eq_zero_of_notMem_tsupport hnc
        have hfc0 : fderiv ℝ (cutN d N) p.2 = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hnc (tsupport_fderiv_subset ℝ hm)
        have hg0 : gradient (cutN d N) p.2 = 0 := by ext i; rw [gradient_coord i, hfc0]; simp
        simp [hc0, hg0]
    · rw [indicator_of_notMem fun h => hs h.1, indicator_of_notMem fun h => hs h.1]
  -- Step 2: Pass N = n + 1 → ∞ for fixed M > 0, 0 < ε < t.
  have hstep_N : ∀ {M ε : ℝ}, 0 < M → 0 < ε → ε < t →
      (∫ x, phiTrunc M (ρ t x) (R x)) - (∫ x, phiTrunc M (ρ ε x) (R x)) =
        -∫ p in Ioc ε t ×ˢ (univ : Set (Euc d)),
          hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2 := by
    intro M ε hM hε hεt
    let Nn : ℕ → ℝ := fun n => (n : ℝ) + 1
    have hNn : ∀ n, 0 < Nn n := fun _ => by positivity
    have hlhs_tau : ∀ τ ≥ 0,
        Tendsto (fun n => ∫ x, cutN d (Nn n) x * phiTrunc M (ρ τ x) (R x)) atTop
          (nhds (∫ x, phiTrunc M (ρ τ x) (R x))) := by
      intro τ hτ
      have hdom : Integrable (fun x => M * (ρ τ x + R x)) :=
        ((hρ_int τ hτ).1.add hR_int.1).const_mul M
      have ht := tendsto_integral_filter_of_dominated_convergence (fun x => M * (ρ τ x + R x))
        (Eventually.of_forall fun n => ((hcut_cd _ (hNn n)).continuous.mul
          (hphi_cont hM hτ)).aestronglyMeasurable)
        (Eventually.of_forall fun n => Eventually.of_forall fun x => by
          change ‖cutN d (Nn n) x * phiTrunc M (ρ τ x) (R x)‖ ≤ _
          rw [norm_mul, Real.norm_of_nonneg (hcut_01 _ (hNn n) x).1, Real.norm_eq_abs]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hcut_01 _ (hNn n) x).2).trans ?_
          refine (abs_phiTrunc_le hM (hρ_pos τ hτ x) (hR_pos x)).trans
            (mul_le_mul_of_nonneg_left ?_ hM.le)
          exact (abs_le.mpr ⟨by linarith [hρ_pos τ hτ x, hR_pos x],
            by linarith [hρ_pos τ hτ x, hR_pos x]⟩ : |ρ τ x - R x| ≤ ρ τ x + R x))
        hdom
        (Eventually.of_forall fun x => by simpa using (hcut_tend x).mul_const _)
      exact ht
    let Qε : Set (ℝ × Euc d) := Ioc ε t ×ˢ univ
    have hmQε : MeasurableSet Qε := measurableSet_Ioc.prod MeasurableSet.univ
    have hQε_sub : Qε ⊆ QT := prod_mono (Ioc_subset_Ioc hε.le (by linarith)) Subset.rfl
    have hlogQ := hlog_ratio_asm hmQε fun p hp => ⟨(hε.trans hp.1.1).le, trivial⟩
    have hrhs_t : Tendsto (fun n => ∫ p in Qε,
        (inner ℝ (J p.1 p.2) (gradient (cutN d (Nn n)) p.2) *
            gTrunc M (Real.log (ρ p.1 p.2 / R p.2)) +
          cutN d (Nn n) p.2 * hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2)) atTop
        (nhds (∫ p in Qε, hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2)) := by
      have hdom : IntegrableOn (fun p : ℝ × Euc d => (Cψ * M) * ‖J p.1 p.2‖ + dissMaj p) Qε :=
        (((hJ_int.mono_set hQε_sub).norm.const_mul (Cψ * M)).add (hdiss_int.mono_set hQε_sub))
      have hgn_cont : ∀ n, Continuous (gradient (cutN d (Nn n))) := fun n =>
        (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
          ((hcut_cd _ (hNn n)).continuous_fderiv top_enat_ne_zero)
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p : ℝ × Euc d => (Cψ * M) * ‖J p.1 p.2‖ + dissMaj p)
        (Eventually.of_forall fun n =>
          ((continuous_inner.comp_aestronglyMeasurable
            ((hJ_int.aestronglyMeasurable.mono_set hQε_sub).prodMk
              ((hgn_cont n).comp continuous_snd).aestronglyMeasurable)).mul
            ((gTrunc_contDiff M).continuous.comp_aestronglyMeasurable hlogQ)).add
          (((((hcut_cd _ (hNn n)).continuous.comp continuous_snd).aestronglyMeasurable).mul
            (hat_cont.comp_aestronglyMeasurable ((continuous_id.div_const
              (M)).comp_aestronglyMeasurable hlogQ))).mul (hdiss_asm hQε_sub)))
        (Eventually.of_forall fun n => (ae_restrict_mem hmQε).mono fun p hp => by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            have h1 : Cψ / Nn n ≤ Cψ :=
              div_le_self hCψ (by dsimp [Nn]; linarith [Nat.cast_nonneg (α := ℝ) n])
            calc |inner ℝ (J p.1 p.2) (gradient (cutN d (Nn n)) p.2)| *
                    |gTrunc M (Real.log (ρ p.1 p.2 / R p.2))|
                ≤ (‖J p.1 p.2‖ * (Cψ / Nn n)) * M :=
                  mul_le_mul ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_left (hcut_grad _ (hNn n) p.2) (norm_nonneg _)))
                    (abs_gTrunc_le_bound hM _) (abs_nonneg _)
                    (mul_nonneg (norm_nonneg _) (div_nonneg hCψ (hNn n).le))
              _ ≤ (‖J p.1 p.2‖ * Cψ) * M := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) hM.le
              _ = (Cψ * M) * ‖J p.1 p.2‖ := by ring
          · rw [norm_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
              abs_of_nonneg (hcut_01 _ (hNn n) p.2).1, abs_of_nonneg (hat_nonneg _)]
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (mul_le_one₀ (hcut_01 _ (hNn n) p.2).2 (hat_nonneg _) (hat_le_one _))).trans
              (hdiss_le p.1 (hε.trans hp.1.1).le p.2))
        hdom
        ((ae_restrict_mem hmQε).mono fun p _ => by
          have ht0 : Tendsto (fun n => inner ℝ (J p.1 p.2) (gradient (cutN d (Nn n)) p.2) *
              gTrunc M (Real.log (ρ p.1 p.2 / R p.2))) atTop (nhds 0) := by
            have hdiv : Tendsto (fun n : ℕ => ‖J p.1 p.2‖ * (Cψ / Nn n) * M) atTop (nhds 0) := by
              simpa using ((tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
                Tendsto (fun n : ℕ => Cψ / Nn n) atTop (nhds 0)).const_mul ‖J p.1 p.2‖).mul_const M
            refine squeeze_zero_norm (fun n => ?_) hdiv
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hcut_grad _ (hNn n) p.2) (norm_nonneg _)))
              (abs_gTrunc_le_bound hM _) (abs_nonneg _)
              (mul_nonneg (norm_nonneg _) (div_nonneg hCψ (hNn n).le))
          have ht1 : Tendsto (fun n => cutN d (Nn n) p.2 *
              hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2) atTop
              (nhds (hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2)) := by
            simpa using ((hcut_tend p.2).mul_const _).mul_const _
          simpa using ht0.add ht1)
    exact tendsto_nhds_unique ((hlhs_tau t ht.le).sub (hlhs_tau ε hε.le))
      (hrhs_t.neg.congr fun n => (hstep_k hM (hNn n) hε hεt).symm)
  -- Step 3: Pass ε_n = t / (n + 2) → 0⁺ for fixed M > 0.
  let Qt : Set (ℝ × Euc d) := Ioc 0 t ×ˢ univ
  have hmQt : MeasurableSet Qt := measurableSet_Ioc.prod MeasurableSet.univ
  have hQt_sub : Qt ⊆ QT := prod_mono (Ioc_subset_Ioc_right (by linarith)) Subset.rfl
  have hstep_eps : ∀ {M : ℝ}, 0 < M →
      (∫ x, phiTrunc M (ρ t x) (R x)) - (∫ x, phiTrunc M (ρ 0 x) (R x)) =
        -∫ p in Qt, hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2 := by
    intro M hM
    let εn : ℕ → ℝ := fun n => t / ((n : ℝ) + 2)
    have hεn_pos : ∀ n, 0 < εn n := fun _ => div_pos ht (by positivity)
    have hεn_lt : ∀ n, εn n < t := fun n =>
      div_lt_self ht (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hεn_tend : Tendsto εn atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hεn_within : Tendsto εn atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hεn_tend, Eventually.of_forall hεn_pos⟩
    have hphi_i : ∀ τ ≥ 0, Integrable (fun x => phiTrunc M (ρ τ x) (R x)) := fun τ hτ =>
      (((hρ_int τ hτ).1.add hR_int.1).const_mul M).mono' (hphi_cont hM hτ).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          refine (abs_phiTrunc_le hM (hρ_pos τ hτ x) (hR_pos x)).trans
            (mul_le_mul_of_nonneg_left ?_ hM.le)
          exact (abs_le.mpr ⟨by linarith [hρ_pos τ hτ x, hR_pos x],
            by linarith [hρ_pos τ hτ x, hR_pos x]⟩ : |ρ τ x - R x| ≤ ρ τ x + R x))
    have hlhs_0 : Tendsto (fun n => ∫ x, phiTrunc M (ρ (εn n) x) (R x)) atTop
        (nhds (∫ x, phiTrunc M (ρ 0 x) (R x))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using (hρ_l1_zero.comp hεn_within).const_mul M)
      rw [← integral_sub (hphi_i (εn n) (hεn_pos n).le) (hphi_i 0 le_rfl), ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (((hρ_int (εn n) (hεn_pos n).le).1.sub (hρ_int 0 le_rfl).1).abs.const_mul M)
          (Eventually.of_forall fun x => ?_))
      dsimp only; rw [Real.norm_eq_abs]
      exact phiTrunc_lipschitz hM (hρ_pos (εn n) (hεn_pos n).le x) (hρ_pos 0 le_rfl x) (hR_pos x)
    have hlogQt := hlog_ratio_asm hmQt fun p hp => ⟨hp.1.1.le, trivial⟩
    have hfn_asm : AEStronglyMeasurable
        (fun p : ℝ × Euc d => hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2)
        (volume.restrict Qt) :=
      (hat_cont.comp_aestronglyMeasurable ((continuous_id.div_const (M)).comp_aestronglyMeasurable
        hlogQt)).mul (hdiss_asm hQt_sub)
    have hrhs_e : Tendsto (fun n => ∫ p in Ioc (εn n) t ×ˢ (univ : Set (Euc d)),
        hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2) atTop
        (nhds (∫ p in Qt, hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2)) := by
      have heq : ∀ n, (∫ p in Ioc (εn n) t ×ˢ (univ : Set (Euc d)),
          hat (Real.log (ρ p.1 p.2 / R p.2) / M) * dissFn p.1 p.2) =
          ∫ p in Qt, (Ioc (εn n) t ×ˢ (univ : Set (Euc d))).indicator
            (fun q => hat (Real.log (ρ q.1 q.2 / R q.2) / M) * dissFn q.1 q.2) p := fun n => by
        rw [setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
          inter_eq_self_of_subset_right (prod_mono (Ioc_subset_Ioc_left (hεn_pos n).le) Subset.rfl)]
      simp_rw [heq]
      refine tendsto_integral_filter_of_dominated_convergence dissMaj
        (Eventually.of_forall fun n => hfn_asm.indicator
          (measurableSet_Ioc.prod MeasurableSet.univ))
        (Eventually.of_forall fun n => (ae_restrict_mem hmQt).mono fun p hp => by
          by_cases hm : p ∈ Ioc (εn n) t ×ˢ (univ : Set (Euc d))
          · rw [indicator_of_mem hm, norm_mul, Real.norm_of_nonneg (hat_nonneg _),
              Real.norm_eq_abs]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hat_le_one _)).trans
              (hdiss_le p.1 hp.1.1.le p.2)
          · rw [indicator_of_notMem hm, norm_zero]
            exact (abs_nonneg _).trans (hdiss_le p.1 hp.1.1.le p.2))
        (hdiss_int.mono_set hQt_sub)
        ((ae_restrict_mem hmQt).mono fun p hp => tendsto_const_nhds.congr' (by
          filter_upwards [hεn_tend.eventually (gt_mem_nhds hp.1.1)] with n hn
          have hpm : p ∈ Ioc (εn n) t ×ˢ (univ : Set (Euc d)) := ⟨⟨hn, hp.1.2⟩, trivial⟩
          exact (indicator_of_mem hpm (f := fun q : ℝ × Euc d =>
            hat (Real.log (ρ q.1 q.2 / R q.2) / M) * dissFn q.1 q.2)).symm))
    exact tendsto_nhds_unique (tendsto_const_nhds.sub hlhs_0)
      (hrhs_e.neg.congr fun n => (hstep_N hM (hεn_pos n) (hεn_lt n)).symm)
  -- Step 4: Pass M = m + 1 → ∞.
  let Mm : ℕ → ℝ := fun m => (m : ℝ) + 1
  have hMm : ∀ m, 0 < Mm m := fun _ => by positivity
  have hlhs_M : ∀ τ ≥ 0,
      Tendsto (fun m => ∫ x, phiTrunc (Mm m) (ρ τ x) (R x)) atTop
        (nhds (∫ x, Real.log (ρ τ x / R x) * ρ τ x)) := by
    intro τ hτ
    have hρc : Continuous (ρ τ) := hρ_cont.comp_continuous
      (continuous_const.prodMk continuous_id) fun x => ⟨hτ, trivial⟩
    have hlogc : Continuous (fun x => Real.log (ρ τ x / R x)) :=
      Continuous.log (hρc.div hR.continuous fun x => (hR_pos x).ne')
        fun x => (div_pos (hρ_pos τ hτ x) (hR_pos x)).ne'
    let dom1 : Euc d → ℝ := fun x =>
      (|Real.log (ρ τ x)| ^ 2 * ρ τ x + |Real.log (R x)| ^ 2 * ρ τ x) + 2 * ρ τ x
    have hdom1 : Integrable dom1 :=
      ((hlogρ_l2 τ hτ).add (hlogR_l2 τ hτ)).add ((hρ_int τ hτ).1.const_mul 2)
    have h1_int : ∀ m, Integrable (fun x => ρ τ x * gTrunc (Mm m) (Real.log (ρ τ x / R x))) :=
      fun m => hdom1.mono'
        (hρc.mul ((gTrunc_contDiff (Mm m)).continuous.comp hlogc)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          have hrp := hρ_pos τ hτ x
          dsimp only [dom1]; rw [norm_mul, Real.norm_of_nonneg hrp.le, Real.norm_eq_abs]
          have hg := abs_gTrunc_le_abs (Mm m) (Real.log (ρ τ x / R x))
          rw [Real.log_div hrp.ne' (hR_pos x).ne'] at hg
          have htri : |Real.log (ρ τ x) - Real.log (R x)| ≤
              |Real.log (ρ τ x)| + |Real.log (R x)| := abs_sub _ _
          have hle : |gTrunc (Mm m) (Real.log (ρ τ x / R x))| ≤
              (|Real.log (ρ τ x)| ^ 2 + |Real.log (R x)| ^ 2) + 2 := by
            rw [Real.log_div hrp.ne' (hR_pos x).ne']
            nlinarith [hg, htri, sq_nonneg (|Real.log (ρ τ x)| - 1),
              sq_nonneg (|Real.log (R x)| - 1)]
          calc ρ τ x * |gTrunc (Mm m) (Real.log (ρ τ x / R x))|
              ≤ ρ τ x * ((|Real.log (ρ τ x)| ^ 2 + |Real.log (R x)| ^ 2) + 2) :=
                mul_le_mul_of_nonneg_left hle hrp.le
            _ = (|Real.log (ρ τ x)| ^ 2 * ρ τ x + |Real.log (R x)| ^ 2 * ρ τ x) + 2 * ρ τ x := by
                ring)
    have ht1 : Tendsto (fun m => ∫ x, ρ τ x * gTrunc (Mm m) (Real.log (ρ τ x / R x))) atTop
        (nhds (∫ x, Real.log (ρ τ x / R x) * ρ τ x)) :=
      tendsto_integral_filter_of_dominated_convergence dom1
        (Eventually.of_forall fun m => (h1_int m).aestronglyMeasurable)
        (Eventually.of_forall fun m => Eventually.of_forall fun x => by
          have hrp := hρ_pos τ hτ x
          dsimp only [dom1]; rw [norm_mul, Real.norm_of_nonneg hrp.le, Real.norm_eq_abs]
          have hg := abs_gTrunc_le_abs (Mm m) (Real.log (ρ τ x / R x))
          rw [Real.log_div hrp.ne' (hR_pos x).ne'] at hg
          have hle : |gTrunc (Mm m) (Real.log (ρ τ x / R x))| ≤
              (|Real.log (ρ τ x)| ^ 2 + |Real.log (R x)| ^ 2) + 2 := by
            rw [Real.log_div hrp.ne' (hR_pos x).ne']
            nlinarith [hg, abs_sub (Real.log (ρ τ x)) (Real.log (R x)),
              sq_nonneg (|Real.log (ρ τ x)| - 1), sq_nonneg (|Real.log (R x)| - 1)]
          calc ρ τ x * |gTrunc (Mm m) (Real.log (ρ τ x / R x))|
              ≤ ρ τ x * ((|Real.log (ρ τ x)| ^ 2 + |Real.log (R x)| ^ 2) + 2) :=
                mul_le_mul_of_nonneg_left hle hrp.le
            _ = (|Real.log (ρ τ x)| ^ 2 * ρ τ x + |Real.log (R x)| ^ 2 * ρ τ x) + 2 * ρ τ x := by
                ring)
        hdom1
        (Eventually.of_forall fun x => by
          simpa [mul_comm] using (gTrunc_tendsto (Real.log (ρ τ x / R x))).const_mul (ρ τ x))
    have h2_int : ∀ m, Integrable (fun x => remTrunc (Mm m) (ρ τ x) (R x)) := fun m => by
      have hphi_m : Integrable (fun x => phiTrunc (Mm m) (ρ τ x) (R x)) :=
        (((hρ_int τ hτ).1.add hR_int.1).const_mul (Mm m)).mono'
          (hphi_cont (hMm m) hτ).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            refine (abs_phiTrunc_le (hMm m) (hρ_pos τ hτ x) (hR_pos x)).trans
              (mul_le_mul_of_nonneg_left ?_ (hMm m).le)
            exact (abs_le.mpr ⟨by linarith [hρ_pos τ hτ x, hR_pos x],
              by linarith [hρ_pos τ hτ x, hR_pos x]⟩ : |ρ τ x - R x| ≤ ρ τ x + R x))
      exact ((h1_int m).sub hphi_m).congr (Eventually.of_forall fun x => by
        change ρ τ x * gTrunc (Mm m) (Real.log (ρ τ x / R x)) - phiTrunc (Mm m) (ρ τ x) (R x) =
          remTrunc (Mm m) (ρ τ x) (R x)
        linarith [phiTrunc_eq_sub_rem (M := Mm m) (hρ_pos τ hτ x) (hR_pos x)])
    have ht2 : Tendsto (fun m => ∫ x, remTrunc (Mm m) (ρ τ x) (R x)) atTop (nhds 0) := by
      have h0 : (∫ x, (ρ τ x - R x)) = 0 := by
        rw [integral_sub (hρ_int τ hτ).1 hR_int.1, (hρ_int τ hτ).2, hR_int.2, sub_self]
      rw [← h0]
      exact tendsto_integral_filter_of_dominated_convergence (fun x => ρ τ x + R x)
        (Eventually.of_forall fun m => (h2_int m).aestronglyMeasurable)
        (Eventually.of_forall fun m => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          refine (abs_remTrunc_le _ _ _).trans ?_
          exact (abs_le.mpr ⟨by linarith [hρ_pos τ hτ x, hR_pos x],
            by linarith [hρ_pos τ hτ x, hR_pos x]⟩ : |ρ τ x - R x| ≤ ρ τ x + R x))
        ((hρ_int τ hτ).1.add hR_int.1)
        (Eventually.of_forall fun x => remTrunc_tendsto (hρ_pos τ hτ x) (hR_pos x))
    refine (by simpa using ht1.sub ht2 : Tendsto _ atTop _).congr fun m => ?_
    rw [← integral_sub (h1_int m) (h2_int m)]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (phiTrunc_eq_sub_rem (hρ_pos τ hτ x) (hR_pos x)).symm)
  have hlogQt := hlog_ratio_asm hmQt fun p hp => ⟨hp.1.1.le, trivial⟩
  have hrhs_M : Tendsto (fun m =>
      ∫ p in Qt, hat (Real.log (ρ p.1 p.2 / R p.2) / Mm m) * dissFn p.1 p.2) atTop
      (nhds (∫ p in Qt, dissFn p.1 p.2)) :=
    tendsto_integral_filter_of_dominated_convergence dissMaj
      (Eventually.of_forall fun m =>
        (hat_cont.comp_aestronglyMeasurable ((continuous_id.div_const (Mm
          m)).comp_aestronglyMeasurable hlogQt)).mul (hdiss_asm hQt_sub))
      (Eventually.of_forall fun m => (ae_restrict_mem hmQt).mono fun p hp => by
        rw [norm_mul, Real.norm_of_nonneg (hat_nonneg _), Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hat_le_one _)).trans
          (hdiss_le p.1 hp.1.1.le p.2))
      (hdiss_int.mono_set hQt_sub)
      ((ae_restrict_mem hmQt).mono fun p _ => by
        have hm_t : Tendsto Mm atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using ((hat_div_tendsto _).comp hm_t).mul_const _)
  have hfinal_G : (∫ x, Real.log (ρ t x / R x) * ρ t x) -
      (∫ x, Real.log (ρ 0 x / R x) * ρ 0 x) = -∫ p in Qt, dissFn p.1 p.2 :=
    tendsto_nhds_unique ((hlhs_M t ht.le).sub (hlhs_M 0 le_rfl))
      (hrhs_M.neg.congr fun m => (hstep_eps (hMm m)).symm)
  have hdiss_Qt : IntegrableOn (Function.uncurry dissFn) Qt :=
    (hdiss_int.mono_set hQt_sub).mono' (hdiss_asm hQt_sub)
      ((ae_restrict_mem hmQt).mono fun p hp =>
        (Real.norm_eq_abs _).trans_le (hdiss_le p.1 hp.1.1.le p.2))
  rw [Measure.volume_eq_prod] at hdiss_Qt
  rw [hfinal_G, neg_inj, Measure.volume_eq_prod]
  change (∫ p in Ioc 0 t ×ˢ (univ : Set (Euc d)), Function.uncurry dissFn p ∂volume.prod volume) = _
  rw [setIntegral_prod _ hdiss_Qt]
  simp_rw [setIntegral_univ]
  have hG_t : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), ∀ᵐ x, G s x = gradRho s x :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (by linarith))
      (hG_ae.mono fun _ h => h.1)
  refine integral_congr_ae ((hG_t.and (ae_restrict_mem measurableSet_Ioc)).mono
    fun s ⟨hseq, hs⟩ => integral_congr_ae (hseq.mono fun x hx => ?_))
  dsimp only [Function.uncurry, dissFn, J, glogR]
  rw [← inner_flux_eq A b ρ G (hρ_pos s hs.1.le x)]
  simp only [OMA.S_mo_396520.gradLog, hx]

end Mo396520

theorem OMA.solution : type_of% @OMA.S_mo_396520.main := by
  intro d _ ρ gradRho A b R hρ_pos hρ_int hρ_hold hweak _ hb h_pde hR hR_pos hR_int
    hb_l2 hfisher hlogρ_l2 hlogR_l2 hgradlogR_l2 _ hρ_l1_zero t ht
  rcases hρ_hold with ⟨_, _, hα, hhold⟩
  exact Mo396520.relative_entropy_identity ρ gradRho A b R hρ_pos hρ_int
    (hhold.continuousOn hα) hweak (hb.continuous) h_pde hR hR_pos hR_int
    hb_l2 hfisher hlogρ_l2 hlogR_l2 hgradlogR_l2 hρ_l1_zero ht
