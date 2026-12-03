import OMAStatements.S_mo_381008
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section

namespace OMA.S_mo_381008

private theorem zeroExtend_ae {Ω : Set ℝ} {μ : Measure ℝ}
    (hΩ : MeasurableSet Ω) (hμ : μ.restrict Ω = volume.restrict Ω) (u : DomainL2 Ω) :
    (zeroExtend hΩ hμ u : ℝ → ℂ) =ᵐ[μ] Ω.indicator (u : ℝ → ℂ) :=
  MemLp.coeFn_toLp _

private def zeroExtendLinear {Ω : Set ℝ} {μ : Measure ℝ}
    (hΩ : MeasurableSet Ω) (hμ : μ.restrict Ω = volume.restrict Ω) :
    DomainL2 Ω →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := zeroExtend hΩ hμ
  map_add' u v := by
    have h : Ω.indicator (⇑(u + v)) =ᵐ[μ] Ω.indicator (⇑u + ⇑v) := by
      apply (ae_eq_restrict_iff_indicator_ae_eq hΩ).1
      rw [hμ]
      exact Lp.coeFn_add u v
    apply Lp.ext
    filter_upwards [zeroExtend_ae hΩ hμ (u + v), h, zeroExtend_ae hΩ hμ u,
      zeroExtend_ae hΩ hμ v, Lp.coeFn_add (zeroExtend hΩ hμ u) (zeroExtend hΩ hμ v)]
        with x huv hsum hu hv hadd
    rw [huv, hsum, hadd]
    simp only [Pi.add_apply, hu, hv]
    by_cases hx : x ∈ Ω <;> simp [hx]
  map_smul' c u := by
    have h : Ω.indicator (⇑(c • u)) =ᵐ[μ] Ω.indicator (c • ⇑u) := by
      apply (ae_eq_restrict_iff_indicator_ae_eq hΩ).1
      rw [hμ]
      exact Lp.coeFn_smul c u
    apply Lp.ext
    filter_upwards [zeroExtend_ae hΩ hμ (c • u), h, zeroExtend_ae hΩ hμ u,
      Lp.coeFn_smul c (zeroExtend hΩ hμ u)] with x hcu hsmul hu hmul
    change (zeroExtend hΩ hμ (c • u)) x = (c • zeroExtend hΩ hμ u) x
    rw [hcu, hsmul, hmul]
    simp only [Pi.smul_apply, hu]
    by_cases hx : x ∈ Ω <;> simp [hx]
  norm_map' u := by
    change ‖zeroExtend hΩ hμ u‖ = ‖u‖
    rw [zeroExtend, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hΩ, hμ, Lp.norm_def]

private theorem compactInto_iff {m : ℕ} {Ω : Set ℝ} {μ : Measure ℝ}
    (hΩ : MeasurableSet Ω) (hμ : μ.restrict Ω = volume.restrict Ω) :
    CompactInto m Ω hΩ hμ ↔ TotallyBounded (sobolevBall m Ω) :=
  totallyBounded_image_iff (zeroExtendLinear hΩ hμ).isometry.isUniformInducing


private def testDerivative (f : ℝ → ℝ) (k : ℕ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : WholeL2 := by
  have hk : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)
  have hc : Continuous (fun x ↦ Complex.ofReal (iteratedDeriv k f x)) :=
    Complex.continuous_ofReal.comp (hf.continuous_iteratedDeriv k hk)
  have hsupport : HasCompactSupport (iteratedDeriv k f) := by
    have he : iteratedDeriv k f =
        fun x ↦ iteratedFDeriv ℝ k f x (fun _ ↦ 1) :=
      funext fun _ ↦ iteratedDeriv_eq_iteratedFDeriv
    rw [he]
    apply HasCompactSupport.of_support_subset_isCompact (hs.iteratedFDeriv (𝕜 := ℝ) k)
    intro x hx
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport hn
    exact hx (by simp [hz])
  have hs' : HasCompactSupport (fun x ↦ Complex.ofReal (iteratedDeriv k f x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hsupport
    intro x hx
    by_contra hn
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])
  exact (hc.memLp_of_hasCompactSupport hs').toLp _

private theorem testDerivative_coe (f : ℝ → ℝ) (k : ℕ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) :
    (testDerivative f k hf hs : ℝ → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (iteratedDeriv k f x) := by
  unfold testDerivative
  exact MemLp.coeFn_toLp _

private def testJet (m : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : wholeSobolev m :=
  ⟨fun k ↦ testDerivative f k hf hs, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨f, hf, hs, fun k ↦ testDerivative_coe f k hf hs⟩)⟩

private def evalZero (m : ℕ) : wholeSobolev m →L[ℂ] WholeL2 :=
  (ContinuousLinearMap.proj 0).comp (wholeSobolev m).subtypeL

private def wholePairing : WholeL2 →L[ℂ] WholeL2 →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2

private theorem wholePairing_apply (f g : WholeL2) :
    wholePairing f g = ∫ x, f x * g x := by
  exact ContinuousLinearMap.lpPairing_eq_integral _ f g

private theorem wholePairing_bound (f g : WholeL2) :
    ‖wholePairing f g‖ ≤ ‖f‖ * ‖g‖ := by
  let h : Lp ℂ 1 (volume : Measure ℝ) := f • g
  have heq : wholePairing f g = ∫ x, h x := by
    rw [wholePairing_apply]
    apply integral_congr_ae
    exact (Lp.coeFn_lpSMul (r := 1) f g).symm
  rw [heq]
  calc
    ‖∫ x, h x‖ ≤ ∫ x, ‖h x‖ := norm_integral_le_integral_norm _
    _ = ‖h‖ := by
      rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable h),
        Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]
    _ ≤ _ := Lp.norm_smul_le (r := 1) f g

private def negativeOrderCLM (m : ℕ) : WholeL2 →L[ℂ] StrongDual ℂ (wholeSobolev m) :=
  (wholePairing.precompR (Eₗ := wholeSobolev m)).flip (evalZero m)

/-- A smooth cutoff for a compact subset of the real line. -/
private theorem exists_smooth_cutoff {s : Set ℝ} (hs : IsCompact s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, g x ∈ Icc 0 1) ∧ (∀ x ∈ s, g x = 1) ∧
      (∀ x ∉ Metric.thickening δ s, g x = 0) := by
  classical
  obtain ⟨t, hts, ht, hcover⟩ := hs.finite_cover_balls (half_pos hδ)
  let bump (c : ℝ) : ContDiffBump c := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let g (x : ℝ) := 1 - ∏ c ∈ ht.toFinset, (1 - bump c x)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub (contDiff_prod fun c _ ↦ contDiff_const.sub (bump c).contDiff)
  · intro x
    have hn (c : ℝ) : 0 ≤ 1 - bump c x := sub_nonneg.mpr (bump c).le_one
    have hl (c : ℝ) : 1 - bump c x ≤ 1 := sub_le_self _ (bump c).nonneg
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one (fun c _ ↦ hn c) (fun c _ ↦ hl c)),
      sub_le_self _ (Finset.prod_nonneg (fun c _ ↦ hn c))⟩
  · intro x hx
    obtain ⟨c, hct, hc⟩ := mem_iUnion₂.mp (hcover hx)
    have hball : x ∈ Metric.closedBall c (bump c).rIn := Metric.ball_subset_closedBall hc
    have hprod : ∏ d ∈ ht.toFinset, (1 - bump d x) = 0 :=
      Finset.prod_eq_zero (ht.mem_toFinset.mpr hct) (by rw [(bump c).one_of_mem_closedBall hball, sub_self])
    simp [g, hprod]
  · intro x hx
    have hbump (c : ℝ) (hc : c ∈ ht.toFinset) : bump c x = 0 := by
      apply (bump c).zero_of_le_dist
      exact le_of_not_gt (fun h ↦ hx (Metric.mem_thickening_iff.mpr
        ⟨c, hts (ht.mem_toFinset.mp hc), h⟩))
    have hprod : ∏ c ∈ ht.toFinset, (1 - bump c x) = 1 :=
      Finset.prod_eq_one (fun c hc ↦ by rw [hbump c hc, sub_zero])
    simp [g, hprod]

/-- Locally integrable functions on the real line are determined by their smooth test integrals. -/
private theorem ae_zero_of_smooth_test_integrals {f : ℝ → ℂ}
    (hf : LocallyIntegrable f volume)
    (htest : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x, g x • f x = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), f x = 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hf
  intro s hs
  obtain ⟨δ, δpos, hK⟩ := hs.exists_isCompact_cthickening
  let K := Metric.cthickening δ s
  obtain ⟨u, _, hu, hulim⟩ := exists_seq_strictAnti_tendsto' δpos
  choose g hg hgval hgone hgzero using fun n ↦ exists_smooth_cutoff hs (hu n).1
  have hsub (n : ℕ) : Metric.thickening (u n) s ⊆ K :=
    Metric.thickening_subset_cthickening_of_le (hu n).2.le s
  have hgcompact (n : ℕ) : HasCompactSupport (g n) := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    exact hsub n (by by_contra hn; exact hx (hgzero n x hn))
  have hlim : Tendsto (fun n ↦ ∫ x, g n x • f x) atTop (𝓝 (∫ x in s, f x)) := by
    rw [← integral_indicator hs.measurableSet]
    refine tendsto_integral_of_dominated_convergence (K.indicator fun x ↦ ‖f x‖) ?_ ?_ ?_ ?_
    · exact fun n ↦ (hg n).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable
    · rw [integrable_indicator_iff hK.measurableSet]
      exact (hf.integrableOn_isCompact hK).norm
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (hgval n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hgval n x).2
      · simp [hx, hgzero n x (fun h ↦ hx (hsub n h))]
    · filter_upwards with x
      by_cases hx : x ∈ s
      · simpa only [hgone _ x hx, one_smul, indicator_of_mem hx] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ f x) atTop (𝓝 (f x)))
      · rw [indicator_of_notMem hx]
        apply tendsto_const_nhds.congr'
        obtain ⟨ε, hε, hxt⟩ : ∃ ε > 0, x ∉ Metric.thickening ε s := by
          rw [← hs.isClosed.closure_eq, Metric.closure_eq_iInter_thickening s] at hx
          simp only [mem_iInter, not_forall] at hx
          obtain ⟨ε, hε, hxt⟩ := hx
          exact ⟨ε, hε, hxt⟩
        filter_upwards [(tendsto_order.1 hulim).2 ε hε] with n hn
        rw [hgzero n x (fun h ↦ hxt (Metric.thickening_mono hn.le s h)), zero_smul]
  have hz (n : ℕ) : (∫ x, g n x • f x) = 0 := htest _ (hg n) (hgcompact n)
  exact Eq.symm (by simpa only [hz, tendsto_const_nhds_iff] using hlim)

private theorem negativeOrderCLM_injective (m : ℕ) : Function.Injective (negativeOrderCLM m) := by
  apply (injective_iff_map_eq_zero (negativeOrderCLM m)).2
  intro f hf
  have hzero : ∀ᵐ x ∂(volume : Measure ℝ), f x = 0 := by
    apply ae_zero_of_smooth_test_integrals
      ((Lp.memLp f).locallyIntegrable (by norm_num))
    intro g hg hgs
    have hp := DFunLike.congr_fun hf (testJet m g hg hgs)
    change wholePairing f ((testJet m g hg hgs).val 0) = 0 at hp
    rw [wholePairing_apply] at hp
    rw [← hp]
    apply integral_congr_ae
    have heq : ((testJet m g hg hgs).val 0 : ℝ → ℂ) =ᵐ[volume] fun x ↦ (g x : ℂ) := by
      change (testDerivative g ((0 : Fin (m + 1)) : ℕ) hg hgs : ℝ → ℂ) =ᵐ[volume] _
      simpa only [Fin.val_zero, iteratedDeriv_zero] using testDerivative_coe g 0 hg hgs
    filter_upwards [heq] with x hx
    rw [hx, Complex.real_smul, mul_comm]
  apply Lp.ext
  filter_upwards [hzero, Lp.coeFn_zero ℂ 2 volume] with x hx hz
  exact hx.trans hz.symm

private theorem negativeOrderEmbedding (m : ℕ) (U : Set ℝ) (hU : MeasurableSet U) :
    ∃ j : DomainL2 U →L[ℂ] StrongDual ℂ (wholeSobolev m),
      Function.Injective j ∧
      (∀ (f : DomainL2 U) (w : wholeSobolev m), ‖j f w‖ ≤ ‖f‖ * ‖w‖) ∧
      ∀ (f : DomainL2 U) (w : wholeSobolev m),
        j f w = ∫ x, zeroExtend hU rfl f x * (w.val 0) x := by
  let e : DomainL2 U →ₗᵢ[ℂ] WholeL2 := zeroExtendLinear hU rfl
  refine ⟨(negativeOrderCLM m).comp e.toContinuousLinearMap,
    (negativeOrderCLM_injective m).comp e.injective, ?_, ?_⟩
  · intro f w
    change ‖wholePairing (e f) (w.val 0)‖ ≤ ‖f‖ * ‖w‖
    exact (wholePairing_bound (e f) (w.val 0)).trans (by
      rw [e.norm_map]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w.val 0) (norm_nonneg f))
  · intro f w
    exact wholePairing_apply (e f) (w.val 0)

private def endpoint (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem endpoint_anti : StrictAnti endpoint := by
  intro n k h
  unfold endpoint
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)

private def component (n : ℕ) : Set ℝ := Ioo (endpoint (n + 1)) (endpoint n)

private def counterDomain : Set ℝ := ⋃ n, component n

private theorem counterDomain_open : IsOpen counterDomain :=
  isOpen_iUnion (fun _ ↦ isOpen_Ioo)

private theorem endpoint_notMem (n : ℕ) : endpoint n ∉ counterDomain := by
  intro h
  obtain ⟨k, hk⟩ := mem_iUnion.mp h
  have hl : k < n := by
    by_contra! hkn
    exact (not_lt_of_ge (endpoint_anti.antitone hkn)) hk.2
  exact (not_lt_of_ge (endpoint_anti.antitone (Nat.succ_le_of_lt hl))) hk.1

private theorem component_sub (n : ℕ) : component n ⊆ counterDomain :=
  subset_iUnion component n

private theorem counterDomain_subset : counterDomain ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  have hp : 0 < endpoint (n + 1) := by unfold endpoint; positivity
  have hle : endpoint n ≤ 1 := by simpa [endpoint] using endpoint_anti.antitone (Nat.zero_le n)
  exact ⟨hp.trans hn.1, hn.2.trans_le hle⟩

private theorem component_disjoint {n k : ℕ} (h : n ≠ k) :
    Disjoint (component n) (component k) := by
  wlog hnk : n < k generalizing n k
  · exact (this h.symm (lt_of_le_of_ne (Nat.le_of_not_lt hnk) h.symm)).symm
  refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
  have hle := endpoint_anti.antitone (Nat.succ_le_of_lt hnk)
  exact (not_lt_of_ge (hx.1.le.trans' hle)) hy.2

private theorem component_measure_real_pos (n : ℕ) :
    0 < (volume.restrict counterDomain).real (component n) := by
  have hmeas : MeasurableSet (component n) := measurableSet_Ioo
  rw [measureReal_def, Measure.restrict_apply hmeas, inter_eq_left.mpr (component_sub n)]
  rw [component, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr
    (endpoint_anti (Nat.lt_succ_self n)).le)]
  exact sub_pos.mpr (endpoint_anti (Nat.lt_succ_self n))

private theorem component_measure_finite (n : ℕ) :
    (volume.restrict counterDomain) (component n) ≠ ⊤ := by
  have hmeas : MeasurableSet (component n) := measurableSet_Ioo
  rw [Measure.restrict_apply hmeas, inter_eq_left.mpr (component_sub n), component, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

private def componentScale (n : ℕ) : ℂ :=
  Complex.ofReal (((volume.restrict counterDomain).real (component n) ^ (1 / 2 : ℝ))⁻¹)

private theorem component_measurable (n : ℕ) : MeasurableSet (component n) := measurableSet_Ioo

private def componentUnit (n : ℕ) : DomainL2 counterDomain :=
  indicatorConstLp 2 (component_measurable n) (component_measure_finite n) (componentScale n)

private theorem componentUnit_ae (n : ℕ) :
    (componentUnit n : ℝ → ℂ) =ᵐ[volume.restrict counterDomain]
      (component n).indicator (fun _ ↦ componentScale n) :=
  indicatorConstLp_coeFn (hs := component_measurable n)

private theorem componentUnit_norm (n : ℕ) : ‖componentUnit n‖ = 1 := by
  rw [componentUnit, norm_indicatorConstLp (by norm_num) (by simp), componentScale,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  norm_num
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (component_measure_real_pos n) _).ne'

private theorem interval_integral_zero {Ω : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : Icc a b ⊆ Ω) :
    (∫ x in a..b, (0 : DomainL2 Ω) x) = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  have hν : (volume.restrict Ω).restrict (Ioc a b) = volume.restrict (Ioc a b) :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans h)
  rw [← hν, integral_congr_ae ((ae_restrict_le (μ := volume.restrict Ω)
    (s := Ioc a b)) (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)))]
  exact integral_zero _ _

private theorem component_constant_on_interval {n : ℕ} {a b : ℝ}
    (hab : a ≤ b) (h : Icc a b ⊆ counterDomain) :
    a ∈ component n ↔ b ∈ component n := by
  constructor
  · intro ha
    refine ⟨ha.1.trans_le hab, ?_⟩
    by_contra! hb
    exact endpoint_notMem n (h ⟨ha.2.le, hb⟩)
  · intro hb
    refine ⟨?_, hab.trans_lt hb.2⟩
    by_contra! ha
    exact endpoint_notMem (n + 1) (h ⟨ha, hb.1.le⟩)

private theorem componentUnit_weakDerivative_zero (n : ℕ) :
    WeakDerivative counterDomain (componentUnit n) 0 := by
  refine ⟨(component n).indicator (fun _ ↦ componentScale n),
    (componentUnit_ae n).symm, ?_⟩
  intro a b hab h
  rw [interval_integral_zero hab h]
  have he := component_constant_on_interval (n := n) hab h
  by_cases ha : a ∈ component n
  · simp [ha, he.mp ha]
  · have hb : b ∉ component n := fun hb ↦ ha (he.mpr hb)
    simp [ha, hb]

private theorem zero_weakDerivative_zero (Ω : Set ℝ) : WeakDerivative Ω 0 0 := by
  refine ⟨0, (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm, ?_⟩
  intro a b hab h
  rw [interval_integral_zero hab h]
  simp

private theorem componentUnit_mem (m n : ℕ) :
    componentUnit n ∈ sobolevBall m counterDomain := by
  let w : Fin (m + 1) → DomainL2 counterDomain :=
    fun k ↦ if k = 0 then componentUnit n else 0
  refine ⟨w, by simp [w], ?_, ?_⟩
  · intro k
    simp only [w]
    split <;> simp [componentUnit_norm]
  · intro k
    have hs : k.succ ≠ 0 := Fin.succ_ne_zero k
    by_cases hk : k.castSucc = 0
    · simpa [w, hs, hk] using componentUnit_weakDerivative_zero n
    · simpa [w, hs, hk] using zero_weakDerivative_zero counterDomain

private theorem componentUnit_dist {n k : ℕ} (h : n ≠ k) :
    1 ≤ dist (componentUnit n) (componentUnit k) := by
  rw [dist_eq_norm, ← componentUnit_norm n]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [componentUnit_ae n, componentUnit_ae k,
    Lp.coeFn_sub (componentUnit n) (componentUnit k)] with x hn hk hsub
  change ‖componentUnit n x‖ ≤ ‖(componentUnit n - componentUnit k) x‖
  rw [hsub, Pi.sub_apply]
  change componentUnit n x = (component n).indicator (fun _ ↦ componentScale n) x at hn
  change componentUnit k x = (component k).indicator (fun _ ↦ componentScale k) x at hk
  rw [hn, hk]
  by_cases hx : x ∈ component n
  · have hy : x ∉ component k := fun h' ↦ Set.disjoint_left.mp (component_disjoint h) hx h'
    simp [hx, hy]
  · simp [hx]

private theorem counterDomain_not_compact (m : ℕ) :
    ¬ TotallyBounded (sobolevBall m counterDomain) := by
  intro h
  obtain ⟨centers, hfin, hcov⟩ := Metric.totallyBounded_iff.mp h (1 / 3) (by norm_num)
  have hc (n : ℕ) : ∃ c : centers, dist (componentUnit n) (c : DomainL2 counterDomain) < 1 / 3 := by
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp (hcov (componentUnit_mem m n))
    exact ⟨⟨c, hc⟩, hx⟩
  choose center hcenter using hc
  have hj : Function.Injective center := by
    intro i j hij
    by_contra hne
    have h1 := componentUnit_dist hne
    have h2 := dist_triangle (componentUnit i) (center i : DomainL2 counterDomain) (componentUnit j)
    have hi := hcenter i
    have hj' := hcenter j
    rw [← hij, dist_comm (componentUnit j)] at hj'
    linarith
  have : Finite centers := hfin
  have : Finite ℕ := Finite.of_injective center hj
  exact (Set.infinite_univ : (univ : Set ℕ).Infinite).not_finite (Set.toFinite _)

private theorem counterDomain_counterexample (m : ℕ) :
    ∃ (Ω : Set ℝ) (hΩ : IsOpen Ω), Ω.Nonempty ∧ Ω ⊂ Ioo (0 : ℝ) 1 ∧
      ¬ CompactInto m Ω hΩ.measurableSet rfl ∧
      ∀ h : Ω ⊆ Ioo (0 : ℝ) 1,
        ¬ CompactInto m Ω hΩ.measurableSet (Measure.restrict_restrict_of_subset h) := by
  refine ⟨counterDomain, counterDomain_open, ?_, ?_, ?_, ?_⟩
  · exact (nonempty_Ioo.mpr (endpoint_anti (Nat.lt_succ_self 0))).mono (component_sub 0)
  · refine ssubset_iff_subset_ne.mpr ⟨counterDomain_subset, fun he ↦ ?_⟩
    exact endpoint_notMem 1 (he ▸ (by norm_num [endpoint] : endpoint 1 ∈ Ioo (0 : ℝ) 1))
  · exact fun h ↦ counterDomain_not_compact m
      ((compactInto_iff counterDomain_open.measurableSet rfl).mp h)
  · exact fun hs h ↦ counterDomain_not_compact m
      ((compactInto_iff counterDomain_open.measurableSet _).mp h)


private theorem intervalMeasure_mono {a b x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) :
    (volume : Measure ℝ).restrict (Ioc x y) ≤ volume.restrict (Ioo a b) := by
  rw [restrict_Ioo_eq_restrict_Icc]
  exact Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx hy))

private theorem interval_integrable_of_lp {a b : ℝ} (g : DomainL2 (Ioo a b))
    (x y : Icc a b) : IntervalIntegrable (g : ℝ → ℂ) volume x y := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hg := (memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)))
  exact ⟨hg.mono_measure (intervalMeasure_mono x.2.1 y.2.2),
    hg.mono_measure (intervalMeasure_mono y.2.1 x.2.2)⟩

private theorem integral_norm_bound {a b x y : ℝ} (g : DomainL2 (Ioo a b))
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    ‖∫ t in x..y, g t‖ ≤ ‖g‖ * Real.sqrt (y - x) := by
  let ν := (volume : Measure ℝ).restrict (Ioc x y)
  have hμ : ν ≤ volume.restrict (Ioo a b) := intervalMeasure_mono hx hy
  have hν : ν univ = ENNReal.ofReal (y - x) := by
    simp [ν, Real.volume_Ioc]
  have hg := (Lp.memLp g).aestronglyMeasurable.mono_measure hμ
  have hupper : eLpNorm g 1 ν ≤ eLpNorm g 2 (volume.restrict (Ioo a b)) *
      (ENNReal.ofReal (y - x)) ^ (1 / 2 : ℝ) := by
    calc
      eLpNorm g 1 ν ≤ eLpNorm g 2 ν * ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hg
      _ ≤ _ := by
        rw [hν]
        norm_num
        gcongr
  rw [intervalIntegral.integral_of_le hxy]
  change ‖∫ t, g t ∂ν‖ ≤ _
  calc
    _ ≤ ∫ t, ‖g t‖ ∂ν := norm_integral_le_integral_norm _
    _ = (eLpNorm g 1 ν).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hg]
    _ ≤ (eLpNorm g 2 (volume.restrict (Ioo a b)) *
        (ENNReal.ofReal (y - x)) ^ (1 / 2 : ℝ)).toReal :=
      ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.memLp g).2.ne
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) hupper
    _ = _ := by
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy),
        Lp.norm_def, Real.sqrt_eq_rpow]

private theorem bounded_value_of_unit_norm {a b : ℝ} (hab : a < b)
    {u : DomainL2 (Ioo a b)} (hu : ‖u‖ ≤ 1) (f : ℝ → ℂ)
    (hf : f =ᵐ[volume.restrict (Ioo a b)] (u : ℝ → ℂ)) :
    ∃ x ∈ Ioo a b, ‖f x‖ ≤ 2 * (Real.sqrt (b - a))⁻¹ := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let C := 2 * (Real.sqrt (b - a))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hμ : μ univ ≠ ⊤ := by simp [μ, Real.volume_Ioo]
  let v : DomainL2 (Ioo a b) := indicatorConstLp 2 MeasurableSet.univ hμ (Complex.ofReal C)
  have hv : ‖v‖ = 2 := by
    change ‖indicatorConstLp 2 MeasurableSet.univ hμ (Complex.ofReal C)‖ = 2
    rw [norm_indicatorConstLp (by norm_num) (by simp), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hC, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    dsimp [C]
    rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (sub_pos.mpr hab)).ne', mul_one]
  by_contra! h
  have hvu : ‖v‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have hv' : (v : ℝ → ℂ) =ᵐ[μ] (fun _ ↦ Complex.ofReal C) := by
      simpa [v] using (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
        (hμs := hμ) (c := Complex.ofReal C))
    filter_upwards [hf, hv', ae_restrict_mem measurableSet_Ioo] with x hfx hvx hx
    rw [hvx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC, ← hfx]
    exact (h x hx).le
  linarith

private theorem interval_sub_sqrt_bound {a b : ℝ}
    {g : DomainL2 (Ioo a b)} (hg : ‖g‖ ≤ 1) {z : Ioo a b} (c : ℂ) :
    ∀ x y : Icc a b,
      dist (c + ∫ t in (z : ℝ)..(x : ℝ), g t) (c + ∫ t in (z : ℝ)..(y : ℝ), g t) ≤
        Real.sqrt (dist x y) := by
  intro x y
  wlog hxy : (x : ℝ) ≤ (y : ℝ) generalizing x y
  · rw [dist_comm _ (c + _), dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  let z' : Icc a b := ⟨z, Ioo_subset_Icc_self z.2⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (interval_integrable_of_lp g z' x) (interval_integrable_of_lp g x y)
  rw [dist_comm, dist_eq_norm, show
    (c + ∫ t in (z : ℝ)..(y : ℝ), g t) - (c + ∫ t in (z : ℝ)..(x : ℝ), g t) =
      (∫ t in (x : ℝ)..(y : ℝ), g t) by rw [← hadd]; abel]
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact (integral_norm_bound g x.2.1 hxy y.2.2).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hg)

private theorem sqrt_modulus_equicontinuous {α ι : Type*} [PseudoMetricSpace α] {F : ι → α → ℂ}
    (hF : ∀ i x y, dist (F i x) (F i y) ≤ Real.sqrt (dist x y)) :
    UniformEquicontinuous F := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, ?_⟩
  intro x y hxy i
  exact (hF i x y).trans_lt ((Real.sqrt_lt (dist_nonneg) hε.le).2 hxy)

private theorem compact_sobolev_interval (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (hab : a < b) :
    TotallyBounded (sobolevBall m (Ioo a b)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let C := 2 * (Real.sqrt (b - a))⁻¹
  let A : Set ((Icc a b) →ᵇ ℂ) :=
    {F | (∀ x, ‖F x‖ ≤ C + Real.sqrt (b - a)) ∧
      ∀ x y, dist (F x) (F y) ≤ Real.sqrt (dist x y)}
  have hA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (C + Real.sqrt (b - a)))
      (isCompact_closedBall _ _) A ?_ ?_
    · intro F x hF
      simpa [Metric.mem_closedBall, dist_zero_right] using hF.1 x
    · exact (sqrt_modulus_equicontinuous (fun (F : A) x y ↦ F.2.2 x y)).equicontinuous
  let p : C(ℝ, Icc a b) := ⟨Set.projIcc a b hab.le, continuous_projIcc⟩
  let T : ((Icc a b) →ᵇ ℂ) → DomainL2 (Ioo a b) :=
    fun F ↦ BoundedContinuousFunction.toLp 2 μ ℂ (F.compContinuous p)
  have hT : Continuous T :=
    (BoundedContinuousFunction.toLp 2 μ ℂ).continuous.comp
      (BoundedContinuousFunction.continuous_compContinuous p)
  apply (hA.image hT).totallyBounded.subset
  rintro u ⟨w, hw, hnorm, hweak⟩
  let k : Fin m := ⟨0, by omega⟩
  have h0 : k.castSucc = 0 := Fin.ext rfl
  obtain ⟨f, hf, hfg⟩ := hweak k
  rw [h0, hw] at hf
  have hu : ‖u‖ ≤ 1 := hw ▸ hnorm 0
  let g := w k.succ
  obtain ⟨z, hz, hzf⟩ := bounded_value_of_unit_norm hab hu f hf
  let z' : Ioo a b := ⟨z, hz⟩
  let z'' : Icc a b := ⟨z, Ioo_subset_Icc_self hz⟩
  let F : (Icc a b) → ℂ := fun x ↦ f z + ∫ t in z..(x : ℝ), g t
  have hF (x y : Icc a b) : dist (F x) (F y) ≤ Real.sqrt (dist x y) :=
    interval_sub_sqrt_bound (z := z') (hnorm k.succ) (f z) x y
  have hFc : Continuous F :=
    ((sqrt_modulus_equicontinuous (F := fun _ : Unit ↦ F) (fun _ ↦ hF)).uniformContinuous ()).continuous
  have hFz : F z'' = f z := by
    change f z + (∫ t in z..z, g t) = f z
    simp
  have hbound (x : Icc a b) : dist x z'' ≤ b - a := by
    change dist (x : ℝ) z ≤ _
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [x.2.1, x.2.2, hz.1, hz.2]
  have hFB (x : Icc a b) : ‖F x‖ ≤ C + Real.sqrt (b - a) := by
    calc
      ‖F x‖ ≤ ‖F x - F z''‖ + ‖F z''‖ := by
        rw [add_comm]
        exact norm_le_insert' _ _
      _ ≤ Real.sqrt (b - a) + C := by
        rw [← dist_eq_norm]
        exact add_le_add ((hF x z'').trans (Real.sqrt_le_sqrt (hbound x)))
          (hFz.symm ▸ hzf)
      _ = _ := add_comm _ _
  let FC := BoundedContinuousFunction.ofNormedAddCommGroup F hFc _ hFB
  have hFC : FC ∈ A := ⟨hFB, hF⟩
  refine ⟨FC, subset_closure hFC, ?_⟩
  apply Lp.ext
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℂ (FC.compContinuous p), hf,
    ae_restrict_mem measurableSet_Ioo] with x ht hfx hx
  rw [ht, ← hfx]
  change FC (Set.projIcc a b hab.le x) = f x
  rw [Set.projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
  change f z + (∫ t in z..x, g t) = f x
  rcases le_total z x with hzx | hxz
  · rw [← hfg z x hzx (Icc_subset_Ioo hz.1 hx.2)]
    abel
  · rw [intervalIntegral.integral_symm x z, ← hfg x z hxz (Icc_subset_Ioo hx.1 hz.2)]
    abel

end OMA.S_mo_381008

open OMA.S_mo_381008

theorem OMA.solution : type_of% @OMA.S_mo_381008.main := by
  refine ⟨?_, compact_sobolev_interval, fun m _ ↦ counterDomain_counterexample m,
    negativeOrderEmbedding⟩
  intro m _ Ω U hΩ h
  exact ⟨compactInto_iff hΩ.measurableSet (Measure.restrict_restrict_of_subset h),
    compactInto_iff hΩ.measurableSet rfl⟩
