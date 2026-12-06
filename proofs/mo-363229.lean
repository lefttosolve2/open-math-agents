import OMAStatements.S_mo_363229

/-!
Testing the tracking error against a compactly supported smooth function
gives a square-integrable time signal. Its derivative is the sum of
another square-integrable signal and a constant spatial pairing with Δf.
Integrating over long intervals excludes a nonzero constant. Testing
against every smooth bump shows that Δf vanishes everywhere.
-/
noncomputable section
open scoped ENNReal
open Real Set MeasureTheory Filter Topology Function

namespace OMA.S_mo_363229

theorem dir_smooth {n : ℕ} {f : Space n → ℝ} {k m : WithTop ℕ∞}
    (hf : ContDiff ℝ k f) (h : m+1 ≤ k) (v : Space n) : ContDiff ℝ m (dir v f) :=
  (hf.fderiv_right h).clm_apply contDiff_const

theorem dir_compact {n : ℕ} {f : Space n → ℝ} (hf : HasCompactSupport f) (v : Space n) :
    HasCompactSupport (dir v f) := hf.fderiv_apply ℝ v

theorem lap_cont {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (lap f) := by
  apply continuous_finsetSum
  intro i _
  let v : Space n := EuclideanSpace.single i 1
  exact (dir_smooth (dir_smooth hf (m:=1) (by norm_num) v) (m:=0) (by norm_num) v).continuous

theorem lap_compact {n : ℕ} {f : Space n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (lap f) := by
  apply HasCompactSupport.of_support_subset_isCompact (K:=tsupport f) hf
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  let v : Space n := EuclideanSpace.single i 1
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact hn ((tsupport_fderiv_apply_subset ℝ _).trans (tsupport_fderiv_apply_subset ℝ _) h)

theorem ibp_one {n : ℕ} {f g : Space n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (cg : HasCompactSupport g) (v : Space n) :
    ∫ x, f x * dir v g x = -∫ x, dir v f x * g x := by
  have cf := (dir_smooth hf (m:=0) (by norm_num) v).continuous
  have cg' := (dir_smooth hg (m:=0) (by norm_num) v).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((cf.mul hg.continuous).integrable_of_hasCompactSupport (cg.mul_left (f:=dir v f)))
    ((hf.continuous.mul cg').integrable_of_hasCompactSupport ((dir_compact cg v).mul_left (f:=f)))
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (cg.mul_left (f:=f)))
    (fun x _ ↦ hf.differentiable (by norm_num) x) (fun x _ ↦ hg.differentiable (by norm_num) x)

theorem ibp_lap {n : ℕ} {f g : Space n → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (cg : HasCompactSupport g) :
    ∫ x, lap f x * g x = ∫ x, f x * lap g x := by
  let v (i : Fin n) : Space n := EuclideanSpace.single i 1
  have one (i : Fin n) : (∫ x, dir (v i) (dir (v i) f) x * g x) =
      ∫ x, f x * dir (v i) (dir (v i) g) x := by
    have h₁ := ibp_one (dir_smooth hf (m:=1) (by norm_num) (v i)) (hg.of_le (by norm_num)) cg (v i)
    have h₂ := ibp_one (hf.of_le (by norm_num)) (dir_smooth hg (m:=1) (by norm_num) (v i))
      (dir_compact cg (v i)) (v i)
    linarith
  simp only [lap,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ one i
  · intro i _
    exact (hf.continuous.mul (dir_smooth (dir_smooth hg (m:=1) (by norm_num) (v i))
      (m:=0) (by norm_num) (v i)).continuous).integrable_of_hasCompactSupport
      ((dir_compact (dir_compact cg _) _).mul_left (f:=f))
  · intro i _
    exact ((dir_smooth (dir_smooth hf (m:=1) (by norm_num) (v i))
      (m:=0) (by norm_num) (v i)).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (cg.mul_left (f:=dir (v i) (dir (v i) f)))

theorem cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ sqrt (∫ x, (f x)^2 ∂μ) * sqrt (∫ x, (g x)^2 ∂μ) := by
  have H := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) (p:=2) (q:=2)
    (Real.HolderConjugate.two_two) (f:=f) (g:=g) (by simpa using hf) (by simpa using hg)
  have H' := norm_integral_le_integral_norm (μ:=μ) (fun x ↦ f x * g x)
  simp only [norm_mul] at H'
  refine H'.trans ?_
  simpa [Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.rpow_two,sq_abs] using H

/-- Projection on a fixed spatial L² test preserves square-integrability in time. -/
theorem pairing_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {ν : Measure ℝ} [SFinite ν] {F : ℝ × X → ℝ} {g : X → ℝ}
    (hf : MemLp F 2 (ν.prod μ)) (hg : MemLp g 2 μ) :
    MemLp (fun t ↦ ∫ x, F (t,x) * g x ∂μ) 2 ν := by
  have H := hf.integrable_sq
  have meas := (hf.1.mul (hg.1.comp_snd)).integral_prod_right'
  apply (memLp_two_iff_integrable_sq meas).2
  have hi := H.integral_prod_left.mul_const (∫ x, (g x)^2 ∂μ)
  apply hi.mono' (meas.pow 2)
  filter_upwards [H.prod_right_ae,hf.1.prodMk_left] with t ht hm
  have hs := cauchy ((memLp_two_iff_integrable_sq hm).2 ht) hg
  have ha : 0 ≤ ∫ x, (F (t,x))^2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hb : 0 ≤ ∫ x, (g x)^2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  change ‖(∫ x, F (t,x)*g x ∂μ)^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs,mul_pow,
    Real.sq_sqrt ha,Real.sq_sqrt hb] using hsq

def timeMeasure : Measure ℝ := volume.restrict (Ioi 0)

theorem slice_submeasure {a b : ℝ} (ha : 0 ≤ a) :
    volume.restrict (Ioc a b) ≤ timeMeasure :=
  Measure.restrict_mono (fun x hx ↦ lt_of_le_of_lt ha hx.1) le_rfl

theorem eventually_small_point {P : ℝ → ℝ} (hp : MemLp P 2 timeMeasure) (N : ℝ) :
    ∃ t > max 1 N, |P t| ≤ 1 := by
  by_contra! h
  let M := max 1 N
  have hi : Integrable (fun t ↦ (P t)^2) (volume.restrict (Ioi M)) :=
    hp.integrable_sq.mono_measure (Measure.restrict_mono
      (show Ioi M ⊆ Ioi (0:ℝ) from Ioi_subset_Ioi (by dsimp [M]; positivity)) le_rfl)
  have hone : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Ioi M) := by
    apply hi.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=M))] with t ht
    have hgt := h t ht
    simp only [norm_one]
    nlinarith [sq_abs (P t),sq_nonneg (|P t|-1)]
  simpa [integrableOn_const_iff] using hone

theorem integral_bound {B : ℝ → ℝ} (hb : MemLp B 2 timeMeasure) {T : ℝ} (ht : 1 ≤ T) :
    |∫ t in (1:ℝ)..T, B t| ≤ sqrt (T-1)*sqrt (∫ t, (B t)^2 ∂timeMeasure) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 1 T)
  have hν : ν ≤ timeMeasure := slice_submeasure (by norm_num)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (measure_Ioc_lt_top.ne)
  have h := cauchy (μ:=ν) (memLp_const (1:ℝ)) (hb.mono_measure hν)
  have hh : (∫ t, (B t)^2 ∂ν) ≤ ∫ t, (B t)^2 ∂timeMeasure :=
    integral_mono_measure hν (ae_of_all _ (fun x ↦ sq_nonneg _)) hb.integrable_sq
  rw [intervalIntegral.integral_of_le ht]
  simp only [one_mul,one_pow,integral_const,smul_eq_mul,mul_one] at h
  have eq : ν.real univ = T-1 := by
    simp [ν, Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
  rw [eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (sqrt_nonneg _))

theorem no_persistent_drift {P B : ℝ → ℝ} {c : ℝ} (hp : MemLp P 2 timeMeasure)
    (hb : MemLp B 2 timeMeasure) (hd : ∀ t > 0, HasDerivAt P (B t + c) t) : c = 0 := by
  by_contra hc
  have ha : 0 < |c| := abs_pos.mpr hc
  let K := sqrt (∫ t, (B t)^2 ∂timeMeasure)
  have hK : 0 ≤ K := sqrt_nonneg _
  let R := 2 + |P 1| + (K+1)/|c|
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨T,hT,hP⟩ := eventually_small_point hp (R^2+1)
  have hT1 : 1 < T := lt_of_le_of_lt (le_max_left _ _) hT
  have hTR : R^2+1 < T := lt_of_le_of_lt (le_max_right _ _) hT
  have hν := slice_submeasure (a:=1) (b:=T) (by norm_num)
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 1 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hi : IntervalIntegrable B volume 1 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT1.le).2 ((hb.mono_measure hν).integrable (by norm_num))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(1:ℝ)) (b:=T)
    (fun x hx ↦ hd x (lt_of_lt_of_le (by norm_num) (show x ∈ Icc 1 T from
      uIcc_of_le hT1.le ▸ hx).1)) (hi.add (intervalIntegrable_const))
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul] at he
  have hbound := integral_bound hb hT1.le
  have identity : c*(T-1) = P T - P 1 - ∫ t in (1:ℝ)..T, B t := by linarith [he]
  have hab : |c| *(T-1) ≤ 1+|P 1|+sqrt (T-1)*K := by
    calc
      _ = |c*(T-1)| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hT1.le)]
      _ = _ := congrArg abs identity
      _ ≤ |P T - P 1| + |∫ t in (1:ℝ)..T, B t| := abs_sub _ _
      _ ≤ _ := by dsimp [K]; linarith [abs_sub (P T) (P 1)]
  let z := sqrt (T-1)
  have hz : z^2 = T-1 := Real.sq_sqrt (sub_nonneg.mpr hT1.le)
  have hz0 : 0 ≤ z := sqrt_nonneg _
  have hzr : R < z := by nlinarith
  have hlarge : K+1 < |c| *z := by
    have hdiv : (K+1)/|c| < z := by dsimp [R] at hzr; linarith [abs_nonneg (P 1)]
    simpa only [mul_comm] using (div_lt_iff₀ ha).mp hdiv
  have hbig : 1 + |P 1| < z := by dsimp [R] at hzr; linarith [div_nonneg (by linarith : 0 ≤ K+1) ha.le]
  have bound := mul_le_mul_of_nonneg_right hlarge.le hz0
  change |c| *(T-1) ≤ 1+|P 1|+z*K at hab
  rw [← hz] at hab
  nlinarith

/-- Differentiate a compactly weighted integral when the parameter derivative
is jointly continuous in a closed parameter interval surrounding the point. -/
theorem weighted_deriv {n : ℕ} {f : Space n → ℝ} (hf : Continuous f) (hK : HasCompactSupport f)
    {a b x : ℝ} (ha : a < x) (hb : x < b) {u du : ℝ → Space n → ℝ}
    (hc : ∀ v ∈ Icc a b, Continuous (u v))
    (hdc : ∀ v ∈ Icc a b, Continuous (du v))
    (hc2 : ContinuousOn du.uncurry (Icc a b ×ˢ tsupport f))
    (hd : ∀ v ∈ Icc a b, ∀ s, HasDerivAt (fun y ↦ u y s) (du v s) v) :
    HasDerivAt (fun v ↦ ∫ s, u v s * f s) (∫ s, du x s * f s) x := by
  let K := tsupport f
  have hk : IsCompact K := hK
  have hx : x ∈ Icc a b := ⟨ha.le,hb.le⟩
  have hn : Icc a b ∈ 𝓝 x := Icc_mem_nhds ha hb
  have hcw : ContinuousOn (fun z : ℝ × Space n ↦ ‖du z.1 z.2 * f z.2‖) (Icc a b ×ˢ K) :=
    (hc2.mul (hf.comp continuous_snd).continuousOn).norm
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hk).bddAbove_image hcw
  have eqint (g : Space n → ℝ) : ∫ s in K, g s * f s = ∫ s, g s * f s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
      rw [image_eq_zero_of_notMem_tsupport hs,mul_zero]
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := fun v s ↦ u v s * f s)
    (F' := fun v s ↦ du v s * f s) (bound := fun _ ↦ M) hn
    (Filter.mem_of_superset hn (fun v hv ↦ ((hc v hv).mul hf).aestronglyMeasurable))
    (((hc x hx).mul hf).continuousOn.integrableOn_compact hk)
    (((hdc x hx).mul hf).aestronglyMeasurable)
    ((ae_restrict_mem hk.measurableSet).mono (fun s hs v hv ↦
      hM (mem_image_of_mem _ (mk_mem_prod hv hs))))
    (integrableOn_const hk.measure_ne_top)
    (ae_of_all _ (fun s v hv ↦ (hd v hv s).mul_const (f s)))
  simpa only [eqint] using H.2

theorem cylinder_open (n : ℕ) : IsOpen (cylinder n) := isOpen_Ioi.prod isOpen_univ

theorem cylinder_measure (n : ℕ) :
    (volume : Measure (ℝ × Space n)).restrict (cylinder n) = timeMeasure.prod volume := by
  rw [Measure.volume_eq_prod, cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

theorem residual_cont {n : ℕ} {u : ℝ → Space n → ℝ} (hu : Regular u) :
    ContinuousOn (residual u) (cylinder n) := hu.timeContinuous.sub hu.lapContinuous

theorem tracking_cont {n : ℕ} {u : ℝ → Space n → ℝ} {f : Space n → ℝ}
    (hu : Regular u) (hf : Continuous f) :
    ContinuousOn (tracking u f) (cylinder n) := hu.continuous.sub (hf.comp continuous_snd).continuousOn

theorem sq_mem {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ}
    (hm : AEStronglyMeasurable a μ) (h : (∫⁻ x, ENNReal.ofReal ((a x)^2) ∂μ) < ⊤) :
    MemLp a 2 μ := by
  apply (memLp_two_iff_integrable_sq hm).2
  refine ⟨hm.pow 2, ?_⟩
  have pos (x : X) : |(a x)^2| = (a x)^2 := abs_of_nonneg (sq_nonneg _)
  simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs,pos] using h

theorem finite_action_terms {n : ℕ} {u : ℝ → Space n → ℝ} {f : Space n → ℝ}
    (hu : Regular u) (hf : Continuous f) (h : action u f < ⊤) :
    MemLp (residual u) 2 (timeMeasure.prod volume) ∧ MemLp (tracking u f) 2 (timeMeasure.prod volume) := by
  rw [← cylinder_measure]
  have H := ENNReal.add_lt_top.mp h
  exact ⟨sq_mem ((residual_cont hu).aestronglyMeasurable (cylinder_open n).measurableSet) H.1,
    sq_mem ((tracking_cont hu hf).aestronglyMeasurable (cylinder_open n).measurableSet) H.2⟩

theorem timeD_slice {n : ℕ} {u : ℝ → Space n → ℝ} (hu : Regular u) {t : ℝ} (ht : 0 < t) :
    Continuous (timeD u t) := by
  exact hu.timeContinuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x ↦ show (t,x) ∈ cylinder n from ⟨ht, mem_univ x⟩)

theorem test_derivative {n : ℕ} {u : ℝ → Space n → ℝ} {f φ : Space n → ℝ}
    (hu : Regular u) (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x, tracking u f (s,x) * φ x)
      (((∫ x, residual u (t,x) * φ x) + (∫ x, tracking u f (t,x) * lap φ x)) +
        (∫ x, lap f x * φ x)) t := by
  have pos {v : ℝ} (hv : v ∈ Icc (t/2) (t+1)) : 0 < v := by linarith [hv.1]
  have d := weighted_deriv hφ.continuous hc (a:=t/2) (b:=t+1) (x:=t)
    (by linarith) (by linarith) (u:=fun v x ↦ u v x - f x) (du:=timeD u)
    (fun v hv ↦ (hu.spaceSmooth v (pos hv)).continuous.sub hf.continuous)
    (fun v hv ↦ timeD_slice hu (pos hv))
    (hu.timeContinuous.mono (fun z hz ↦ ⟨pos hz.1,mem_univ _⟩))
    (fun v hv x ↦ ((hu.timeSmooth v (pos hv) x).hasDerivAt).sub_const (f x))
  have mul_int (g k : Space n → ℝ) (hg : Continuous g) (hk : Continuous k)
      (hkc : HasCompactSupport k) : Integrable (fun x ↦ g x * k x) := by
    exact (hg.mul hk).integrable_of_hasCompactSupport (hkc.mul_left (f:=g))
  have dut := timeD_slice hu ht
  have hut := hu.spaceSmooth t ht
  have ph := lap_cont hφ
  have phc := lap_compact hc
  have first : (∫ x, residual u (t,x) * φ x) =
      (∫ x, timeD u t x * φ x) - ∫ x, lap (u t) x * φ x := by
    simp only [residual,sub_mul]
    exact integral_sub (mul_int _ _ dut hφ.continuous hc)
      (mul_int _ _ (lap_cont hut) hφ.continuous hc)
  have second : (∫ x, tracking u f (t,x) * lap φ x) =
      (∫ x, u t x * lap φ x) - ∫ x, f x * lap φ x := by
    simp only [tracking,sub_mul]
    exact integral_sub (mul_int _ _ hut.continuous ph phc) (mul_int _ _ hf.continuous ph phc)
  rw [first,second,ibp_lap hut hφ hc,ibp_lap hf hφ hc]
  unfold tracking
  convert d using 1 <;> ring

theorem harmonic_of_finite {n : ℕ} {u : ℝ → Space n → ℝ} {f : Space n → ℝ}
    (hu : Regular u) (hf : ContDiff ℝ 2 f) (h : action u f < ⊤) : ∀ x, lap f x = 0 := by
  letI : SFinite timeMeasure := by unfold timeMeasure; infer_instance
  have ⟨hr,hw⟩ := finite_action_terms hu hf.continuous h
  have hl := lap_cont hf
  have he : lap f =ᵐ[volume] (fun _ ↦ 0) := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hl.locallyIntegrable
    intro φ hφ hc
    have h2 : ContDiff ℝ 2 φ := hφ.of_le (show (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)
    have hφm : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
    have hφl : MemLp (lap φ) 2 volume := (lap_cont h2).memLp_of_hasCompactSupport (lap_compact hc)
    have H := no_persistent_drift (pairing_memLp hw hφm)
      ((pairing_memLp hr hφm).add (pairing_memLp hw hφl))
      (fun t ht ↦ test_derivative hu hf h2 hc ht)
    simpa only [smul_eq_mul,mul_comm] using H
  exact congrFun (Measure.eq_of_ae_eq he hl continuous_const)

theorem stationary_regular {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) :
    Regular (fun _ ↦ f) := by
  have hd (t : ℝ) (x : Space n) : timeD (fun _ ↦ f) t x = 0 := by simp [timeD]
  refine ⟨(hf.continuous.comp continuous_snd).continuousOn, ?_, fun _ _ ↦ hf,
    fun _ _ _ ↦ differentiableAt_const _, ((lap_cont hf).comp continuous_snd).continuousOn⟩
  change ContinuousOn (fun z : ℝ × Space n ↦ timeD (fun _ ↦ f) z.1 z.2) _
  simp_rw [hd]
  exact continuousOn_const

theorem stationary_action {n : ℕ} {f : Space n → ℝ} (h : ∀ x, lap f x = 0) :
    action (fun _ ↦ f) f = 0 := by
  simp [action,residual,timeD,tracking,h]

theorem eq_of_zero_action {n : ℕ} {u : ℝ → Space n → ℝ} {f : Space n → ℝ}
    (hu : Regular u) (hf : ContDiff ℝ 2 f) (h : action u f = 0) :
    ∀ t > 0, ∀ x, u t x = f x := by
  have hc := tracking_cont hu hf.continuous
  have hz := (add_eq_zero.mp h).2
  have hem : AEMeasurable (fun z ↦ ENNReal.ofReal ((tracking u f z)^2)) (volume.restrict (cylinder n)) := ((ENNReal.continuous_ofReal.comp_continuousOn (hc.pow 2)).aemeasurable
    (cylinder_open n).measurableSet)
  have h' := (lintegral_eq_zero_iff' hem).mp hz
  have he : u.uncurry =ᵐ[volume.restrict (cylinder n)] (fun z ↦ f z.2) := by
    filter_upwards [h'] with z hz
    change ENNReal.ofReal ((tracking u f z)^2) = 0 at hz
    have hl := ENNReal.ofReal_eq_zero.mp hz
    change u z.1 z.2 = f z.2
    dsimp [tracking] at hl
    nlinarith [sq_nonneg (u z.1 z.2 - f z.2)]
  intro t ht x
  exact Measure.eqOn_open_of_ae_eq he (cylinder_open n) hu.continuous
    (hf.continuous.comp continuous_snd).continuousOn (show (t,x) ∈ cylinder n from ⟨ht,mem_univ _⟩)

end OMA.S_mo_363229

open OMA.S_mo_363229 in
theorem OMA.solution : type_of% @OMA.S_mo_363229.main := by
  intro n f hf
  constructor
  · intro hn u hu
    by_contra h
    exact hn (harmonic_of_finite hu hf (lt_top_iff_ne_top.2 h))
  · intro hh
    have hs := stationary_regular hf
    have hz := stationary_action hh
    refine ⟨hs,hz,?_⟩
    intro u hu hmin
    have h := hmin (fun _ ↦ f) hs
    rw [hz] at h
    exact eq_of_zero_action hu hf (le_antisymm h bot_le)
