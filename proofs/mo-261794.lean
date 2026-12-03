import OMAStatements.S_mo_261794
/- References:
Marcel Kreuter, Sobolev Spaces of Vector-Valued Functions, Proposition 3.1 and Theorem 3.7, 2015. https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.020/abschlussarbeiten/MA_Marcel_Kreuter.pdf
malwin, Strong convergence of differential quotient in L2(0,T;V*), MathOverflow, 2017. https://mathoverflow.net/questions/261794/strong-convergence-of-differential-quotient-in-l20-tv
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Mo261794

lemma supported_interval_integral {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : Function.support f ⊆ Ioo 0 T) :
    (∫ t in 0..T, f t) = ∫ t, f t := by
  rw [intervalIntegral.integral_of_le hT]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  by_contra hn
  exact ht (Ioo_subset_Ioc_self (hf hn))

-- The zero integral keeps the primitive supported inside the time interval.
lemma zero_mean_test_primitive {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ioo 0 T) (hgi : (∫ t in 0..T, g t) = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      tsupport G ⊆ Ioo 0 T ∧ deriv G = g := by
  let G : ℝ → ℝ := fun x => ∫ t in 0..x, g t
  have hInt : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b => hg.continuous.intervalIntegrable a b
  have hDeriv (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hInt 0 x)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hEq : deriv G = g := funext fun x => (hDeriv x).deriv
  have hSmooth : ContDiff ℝ ∞ G := by
    apply contDiff_infty.mpr
    intro n
    cases n with
    | zero =>
      simpa using (show Continuous G from continuous_iff_continuousAt.mpr fun x => (hDeriv x).continuousAt)
    | succ n =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, hEq]
      exact ⟨fun x => (hDeriv x).differentiableAt, by simp, contDiff_infty.mp hg n⟩
  let K := insert (T / 2) (tsupport g)
  have hK : IsCompact K := hgc.insert _
  have hKne : K.Nonempty := ⟨T / 2, mem_insert _ _⟩
  have hKsub : K ⊆ Ioo 0 T := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · constructor <;> linarith
    · exact hgs hx
  obtain ⟨a, ha, hamin⟩ := hK.exists_isLeast hKne
  obtain ⟨b, hb, hbmax⟩ := hK.exists_isGreatest hKne
  have hzero (x : ℝ) (hx : x ∉ Icc a b) : G x = 0 := by
    have hx' : x < a ∨ b < x := by
      by_contra hn
      push Not at hn
      exact hx hn
    rcases hx' with hxa | hbx
    · calc
        G x = ∫ t in 0..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          apply Function.notMem_support.mp
          intro htg
          have hta : a ≤ t := hamin (mem_insert_of_mem _ (subset_tsupport g htg))
          have htmax := ht.2
          exact (not_le_of_gt (max_lt (hKsub ha).1 hxa)) (hta.trans htmax)
        _ = 0 := intervalIntegral.integral_zero
    · have tail (y : ℝ) (hy : b ≤ y) : (∫ t in b..y, g t) = 0 := by
        rw [intervalIntegral.integral_of_le hy]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        apply Function.notMem_support.mp
        intro htg
        exact (not_le_of_gt ht.1) (hbmax (mem_insert_of_mem _ (subset_tsupport g htg)))
      have split (y : ℝ) (hy : b ≤ y) : (∫ t in 0..b, g t) = ∫ t in 0..y, g t := by
        simpa only [tail y hy, add_zero] using
          intervalIntegral.integral_add_adjacent_intervals (hInt 0 b) (hInt b y)
      exact (split x hbx.le).symm.trans ((split T (hKsub hb).2.le).trans hgi)
  have hsG : tsupport G ⊆ Icc a b :=
    closure_minimal (fun x hx => by
      by_contra hxK
      exact hx (hzero x hxK)) isClosed_Icc
  exact ⟨G, hSmooth, HasCompactSupport.intro isCompact_Icc hzero,
    hsG.trans (Icc_subset_Ioo (hKsub ha).1 (hKsub hb).2), hEq⟩

lemma scalar_const_of_weak_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T → (∫ t in 0..T, deriv φ t * f t) = 0) :
    ∀ t ∈ Icc 0 T, f t = f 0 := by
  let bump : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  let ρ := bump.normed volume
  have hρd : ContDiff ℝ ∞ ρ := bump.contDiff_normed
  have hρc : HasCompactSupport ρ := bump.hasCompactSupport_normed
  have hρs : tsupport ρ ⊆ Ioo 0 T := by
    change tsupport (bump.normed volume) ⊆ _
    rw [bump.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by dsimp [bump]; linarith) (by dsimp [bump]; linarith)
  have hρi : (∫ t in 0..T, ρ t) = 1 := by
    rw [supported_interval_integral hT.le ((subset_tsupport ρ).trans hρs)]
    exact bump.integral_normed
  let c := ∫ t in 0..T, ρ t * f t
  have hInt (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable (fun t => g t * f t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((hg.continuousOn.mul hf).integrableOn_compact isCompact_Icc)
  have hz : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T → (∫ t in 0..T, φ t * (f t - c)) = 0 := by
    intro φ hφ hφc hφs
    let m := ∫ t in 0..T, φ t
    let g := φ - m • ρ
    have hg : ContDiff ℝ ∞ g := hφ.sub (contDiff_const.smul hρd)
    have hgc : HasCompactSupport g := hφc.sub (hρc.smul_left (f := fun _ : ℝ => m))
    have hgs : tsupport g ⊆ Ioo 0 T := by
      apply (tsupport_sub _ _).trans
      apply union_subset hφs
      exact (tsupport_smul_subset_right (fun _ : ℝ => m) ρ).trans hρs
    have hgi : (∫ t in 0..T, g t) = 0 := by
      change (∫ t in 0..T, φ t - m • ρ t) = 0
      rw [intervalIntegral.integral_sub (g := fun t => m • ρ t)
        (hφ.continuous.intervalIntegrable ..)
        ((hρd.continuous.intervalIntegrable 0 T).smul m),
        intervalIntegral.integral_smul, hρi]
      simp [m, smul_eq_mul]
    obtain ⟨G, hG, hGc, hGs, hD⟩ := zero_mean_test_primitive hT hg hgc hgs hgi
    have htest := h G hG hGc hGs
    rw [hD] at htest
    have heq : (∫ t in 0..T, φ t * f t) = m * c := by
      have he : (fun t => g t * f t) =
          fun t => φ t * f t - m • (ρ t * f t) := by
        funext t
        change (φ t - m * ρ t) * f t = φ t * f t - m * (ρ t * f t)
        ring
      rw [show (∫ t in 0..T, g t * f t) =
        ∫ t in 0..T, φ t * f t - m • (ρ t * f t) from
        congrArg (fun q : ℝ → ℝ => ∫ t in 0..T, q t) he,
        intervalIntegral.integral_sub (g := fun t => m • (ρ t * f t))
          (hInt φ hφ.continuous) ((hInt ρ hρd.continuous).smul m),
        intervalIntegral.integral_smul] at htest
      exact sub_eq_zero.mp htest
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (g := fun t => φ t * c) (hInt φ hφ.continuous)
        ((hφ.continuous.mul continuous_const).intervalIntegrable ..),
      intervalIntegral.integral_mul_const, heq, sub_self]
  have hfc : ContinuousOn (fun t => f t - c) (Icc 0 T) := hf.sub continuousOn_const
  have hae : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) T → f t - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hfc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).locallyIntegrableOn
    intro φ hφ hc hs
    change (∫ t, φ t * (f t - c)) = 0
    rw [← supported_interval_integral hT.le (f := fun t => φ t * (f t - c))]
    · exact hz φ hφ hc hs
    · intro t ht
      apply hs (subset_tsupport φ _)
      exact fun he => ht (by simp [he])
  have hU : IsOpen (Ioo (0 : ℝ) T ∩ (fun t => f t - c) ⁻¹' ({0}ᶜ : Set ℝ)) :=
    (hfc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isClosed_singleton.isOpen_compl
  have hUzero : volume (Ioo (0 : ℝ) T ∩ (fun t => f t - c) ⁻¹' ({0}ᶜ : Set ℝ)) = 0 := by
    rw [ae_iff] at hae
    have he : Ioo (0 : ℝ) T ∩ (fun t => f t - c) ⁻¹' ({0}ᶜ : Set ℝ) =
        {t | ¬(t ∈ Ioo (0 : ℝ) T → f t - c = 0)} := by
      ext t
      exact Classical.not_imp.symm
    rwa [he]
  have hclosed := hfc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
  have hsub : Ioo (0 : ℝ) T ⊆ Icc 0 T ∩ (fun t => f t - c) ⁻¹' ({0} : Set ℝ) := by
    intro t ht
    refine ⟨Ioo_subset_Icc_self ht, ?_⟩
    by_contra hn
    exact (hU.measure_pos volume ⟨t, ht, hn⟩).ne' hUzero
  have hcl := closure_minimal hsub hclosed
  rw [closure_Ioo hT.ne] at hcl
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : f t = c := sub_eq_zero.mp (hcl ht).2
  exact fun t ht => (he t ht).trans (he 0 ⟨le_rfl, hT.le⟩).symm

open OMA.S_mo_261794 in
-- Scalar evaluations identify the pivot image with a Bochner primitive.
lemma pivot_primitive {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (i : V →L[ℝ] H) {T : ℝ} (hT : 0 < T)
    {u : ℝ → H} {v g : ℝ → V →L[ℝ] ℝ} (hu : ContinuousOn u (Icc 0 T))
    (hg : Integrable g volume) (hgv : g =ᵐ[volume.restrict (Ioo 0 T)] v)
    (hw : HasWeakTimeDerivative i T u v) :
    ∀ t ∈ Icc 0 T, pivot i (u t) = pivot i (u 0) + ∫ s in 0..t, g s := by
  intro t ht
  ext z
  let L := ContinuousLinearMap.apply ℝ ℝ z
  let q : ℝ → ℝ := fun s => L (g s)
  let Q : ℝ → ℝ := fun s => ∫ r in 0..s, q r
  let U : ℝ → ℝ := fun s => pivot i (u s) z
  have hq : Integrable q volume := L.integrable_comp hg
  have hQc : Continuous Q := intervalIntegral.continuous_primitive
    (fun _ _ => hq.intervalIntegrable) 0
  have hUc : ContinuousOn U (Icc 0 T) :=
    ((innerSL ℝ).flip (i z)).continuous.comp_continuousOn hu
  have hQac : AbsolutelyContinuousOnInterval Q 0 T :=
    hq.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 T)
  have hQderiv : ∀ᵐ s ∂volume, deriv Q s = q s :=
    (LocallyIntegrable.ae_hasDerivAt_integral hq.locallyIntegrable).mono fun s hs => (hs 0).deriv
  have hgv' : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) T → g s = v s := by
    rw [uIoc_of_le hT.le]
    apply (ae_restrict_iff' measurableSet_Ioc).mp
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T → (∫ s in 0..T, deriv φ s * (U s - Q s)) = 0 := by
    intro φ hφ hφc hφs
    have hφ0 : φ 0 = 0 := Function.notMem_support.mp fun he =>
      (hφs (subset_tsupport φ he)).1.false
    have hφT : φ T = 0 := Function.notMem_support.mp fun he =>
      (hφs (subset_tsupport φ he)).2.false
    have hφac : AbsolutelyContinuousOnInterval φ 0 T :=
      ((contDiff_infty.mp hφ 1).contDiffOn (s := uIcc 0 T)).absolutelyContinuousOnInterval
    have hQtest : (∫ s in 0..T, deriv φ s * Q s) = -(∫ s in 0..T, φ s * q s) := by
      calc
        _ = ∫ s in 0..T, Q s * deriv φ s := by simp only [mul_comm]
        _ = -(∫ s in 0..T, deriv Q s * φ s) := by
          simpa [hφ0, hφT] using hQac.integral_mul_deriv_eq_deriv_mul hφac
        _ = _ := by
          congr 1
          apply intervalIntegral.integral_congr_ae
          filter_upwards [hQderiv] with s hs _
          rw [hs, mul_comm]
    have hUtest : (∫ s in 0..T, deriv φ s * U s) = -(∫ s in 0..T, φ s * q s) := by
      change (∫ s in 0..T, deriv φ s * (pivot i (u s)) z) = _
      rw [hw z φ hφ hφc hφs]
      congr 1
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hgv'] with s hs hsm
      change φ s * (v s) z = φ s * (g s) z
      rw [hs hsm]
    have hd : Continuous (deriv φ) := by
      have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) φ := by
        rw [show (1 : ℕ∞ω) + 1 = ((2 : ℕ) : ℕ∞ω) by norm_num]
        exact contDiff_infty.mp hφ 2
      exact (contDiff_succ_iff_deriv.mp h2).2.2.continuous
    have hIU : IntervalIntegrable (fun s => deriv φ s * U s) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        ((hd.continuousOn.mul hUc).integrableOn_compact isCompact_Icc)
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (g := fun s => deriv φ s * Q s)
        hIU ((hd.mul hQc).intervalIntegrable 0 T),
      hUtest, hQtest, sub_self]
  have hconst := scalar_const_of_weak_zero hT (hUc.sub hQc.continuousOn) hzero t ht
  have hQ0 : Q 0 = 0 := intervalIntegral.integral_same
  change U t - Q t = U 0 - Q 0 at hconst
  rw [hQ0, sub_zero] at hconst
  have hval : Q t = L (∫ s in 0..t, g s) :=
    L.intervalIntegral_comp_comm hg.intervalIntegrable
  exact (sub_eq_iff_eq_add.mp hconst).trans (by rw [hval]; rfl)

end Mo261794

namespace Mo261794

variable {E : Type*} [NormedAddCommGroup E]

lemma eLpNorm_two {f : ℝ → E} {μ : Measure ℝ} :
    eLpNorm f 2 μ = (∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num

lemma square_mass {f : ℝ → E} {μ : Measure ℝ} :
    (eLpNorm f 2 μ) ^ (2 : ℕ) = ∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ := by
  rw [eLpNorm_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma tendsto_translation_mass {g : ℝ → E} (hg : MemLp g 2 volume) :
    Tendsto (fun s : ℝ => ∫⁻ t, ‖g (t + s) - g t‖ₑ ^ (2 : ℕ)) (nhds 0) (nhds 0) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let G := hg.toLp g
  let trans : ℝ → C(ℝ, ℝ) := fun s => ⟨fun t => t + s, continuous_id.add continuous_const⟩
  have htrans : Continuous trans := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst
  let H : ℝ → Lp E 2 (volume : Measure ℝ) :=
    fun s => Lp.compMeasurePreserving (trans s) (measurePreserving_add_right volume s) G
  have hH : Continuous H := continuous_const.compMeasurePreservingLp htrans
    (fun s => measurePreserving_add_right volume s) (by norm_num)
  have hcoe (s : ℝ) : (H s : ℝ → E) =ᵐ[volume] fun t => g (t + s) :=
    (Lp.coeFn_compMeasurePreserving G (measurePreserving_add_right volume s)).trans
      ((measurePreserving_add_right volume s).quasiMeasurePreserving.ae_eq_comp (hg.coeFn_toLp))
  have hG : (G : ℝ → E) =ᵐ[volume] g := hg.coeFn_toLp
  have heq (s : ℝ) : (H s - G : Lp E 2 volume) =ᵐ[volume] (fun t => g (t + s) - g t) := by
    filter_upwards [Lp.coeFn_sub (H s) G, hcoe s, hG] with t h₁ h₂ h₃
    simpa only [Pi.sub_apply, h₂, h₃] using h₁
  have hzero : H 0 - G = 0 := by
    apply Lp.ext
    filter_upwards [heq 0, Lp.coeFn_zero (E := E) (p := (2 : ℝ≥0∞)) (μ := (volume : Measure ℝ))] with t ht hz
    simp only [add_zero, sub_self] at ht
    exact ht.trans hz.symm
  have hcont : Continuous (fun s => ‖H s - G‖ₑ ^ (2 : ℕ)) := by
    have hp : Continuous (fun x : ℝ≥0∞ => x ^ (2 : ℕ)) := by
      simp only [← ENNReal.rpow_natCast]
      exact ENNReal.continuous_rpow_const
    exact hp.comp (hH.sub continuous_const).enorm
  have hlim := hcont.continuousAt (x := (0 : ℝ))
  change Tendsto _ _ (nhds (‖H 0 - G‖ₑ ^ (2 : ℕ))) at hlim
  rw [show ‖H 0 - G‖ₑ ^ (2 : ℕ) = 0 by simp [hzero]] at hlim
  convert hlim using 1
  funext s
  rw [Lp.enorm_def, eLpNorm_congr_ae (heq s), square_mass]

lemma affine_memLp_unit {g : ℝ → E} (hg : MemLp g 2 volume) {h : ℝ}
    (hh : 0 < h) (t : ℝ) :
    MemLp (fun s : ℝ => g (t + h * s)) 2 (volume.restrict (Ioc 0 1)) := by
  have htr : MemLp (fun y => g (t + y)) 2 volume := by
    simpa only [Function.comp_def, add_comm t] using
      hg.comp_measurePreserving (measurePreserving_add_right volume t)
  have hsc : MemLp (fun y => g (t + y)) 2 (Measure.map (fun s : ℝ => h * s) volume) := by
    rw [Real.map_volume_mul_left hh.ne']
    exact htr.smul_measure ENNReal.ofReal_ne_top
  exact (hsc.comp_of_map (by fun_prop)).mono_measure Measure.restrict_le_self

variable [NormedSpace ℝ E]

lemma integral_square_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ univ = 1) {f : ℝ → E} (hf : MemLp f 2 μ) :
    ‖∫ s, f s ∂μ‖ₑ ^ (2 : ℕ) ≤ ∫⁻ s, ‖f s‖ₑ ^ (2 : ℕ) ∂μ := by
  have hc : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hfn : MemLp (fun s => ‖f s‖) (ENNReal.ofReal 2) μ := by simpa using hf.norm
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun s : ℝ => norm_nonneg (f s))
    (Filter.Eventually.of_forall fun _ : ℝ => zero_le_one (α := ℝ)) hfn hc
  have hnorm : ‖∫ s, f s ∂μ‖ ≤ Real.sqrt (∫ s, ‖f s‖ ^ (2 : ℕ) ∂μ) := by
    calc
      _ ≤ ∫ s, ‖f s‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ _ := by
        have hone : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ) = 1 := by simp [Measure.real, hμ]
        have hpow (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 2
        rw [hone, Real.one_rpow, mul_one] at hholder
        simpa only [mul_one, hpow, ← Real.sqrt_eq_rpow] using hholder
  have hnonneg : 0 ≤ ∫ s, ‖f s‖ ^ (2 : ℕ) ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hsq : ‖∫ s, f s ∂μ‖ ^ (2 : ℕ) ≤ ∫ s, ‖f s‖ ^ (2 : ℕ) ∂μ :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hnonneg)
  have hint : Integrable (fun s => ‖f s‖ ^ (2 : ℕ)) μ :=
    hf.integrable_norm_pow (p := 2) (by decide)
  simpa only [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using ENNReal.ofReal_le_ofReal hsq

lemma forward_average_eq [CompleteSpace E] {g : ℝ → E} (hg : MemLp g 2 volume) {h : ℝ}
    (hh : 0 < h) (t : ℝ) :
    (∫ s in (0 : ℝ)..1, g (t + h * s) - g t) =
      h⁻¹ • (∫ s in t..t + h, g s) - g t := by
  have hi : IntervalIntegrable (fun s => g (t + h * s)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (affine_memLp_unit hg hh t).integrable (by norm_num)
  rw [intervalIntegral.integral_sub (g := fun _ => g t) hi intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul]
  congr 1
  calc
    (∫ s in (0 : ℝ)..1, g (t + h * s)) =
        ∫ s in (0 : ℝ)..1, (fun z => g (t + z)) (s * h) := by simp only [mul_comm h]
    _ = h⁻¹ • (∫ s in 0 * h..1 * h, g (t + s)) :=
      intervalIntegral.integral_comp_mul_right (fun z => g (t + z)) hh.ne'
    _ = _ := by
      rw [zero_mul, one_mul, intervalIntegral.integral_comp_add_left, add_zero]

-- Bound the squared averaging error by integrating the squared translation errors.
lemma forward_average_tendsto {g : ℝ → E} (hg : MemLp g 2 volume)
    (hgm : StronglyMeasurable g) :
    Tendsto (fun h : ℝ => eLpNorm
      (fun t => ∫ s in (0 : ℝ)..1, g (t + h * s) - g t) 2 volume)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hν : ν univ = 1 := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  have hmass : Tendsto (fun h : ℝ => ∫⁻ t,
      ‖∫ s in (0 : ℝ)..1, g (t + h * s) - g t‖ₑ ^ (2 : ℕ))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha => False.elim (not_lt_zero ha), ?_⟩
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := exists_between hε
    have hs := (tendsto_order.mp (tendsto_translation_mass hg)).2 η hη
    obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hs
    have hpos : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), 0 < h := self_mem_nhdsWithin
    have hsmall : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), h < δ :=
      nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    filter_upwards [hpos, hsmall] with h hh hhδ
    let M : ℝ → ℝ → ℝ≥0∞ := fun t s => ‖g (t + h * s) - g t‖ₑ ^ (2 : ℕ)
    have hM : Measurable (Function.uncurry M) := by
      have ha : Measurable (fun p : ℝ × ℝ => p.1 + h * p.2) := by fun_prop
      exact ((hgm.comp_measurable ha).sub (hgm.comp_measurable measurable_fst)).measurable.enorm.pow_const 2
    have hmem (t : ℝ) : MemLp (fun s : ℝ => g (t + h * s) - g t) 2 ν :=
      (affine_memLp_unit hg hh t).sub (memLp_const (g t))
    calc
      _ ≤ ∫⁻ t, ∫⁻ s, M t s ∂ν := by
        apply lintegral_mono
        intro t
        change ‖∫ s in (0 : ℝ)..1, g (t + h * s) - g t‖ₑ ^ (2 : ℕ) ≤ ∫⁻ s, M t s ∂ν
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact integral_square_bound hν (hmem t)
      _ = ∫⁻ s, (∫⁻ t, M t s) ∂ν := lintegral_lintegral_swap hM.aemeasurable
      _ ≤ ∫⁻ _ : ℝ, η ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))
          (s := Ioc (0 : ℝ) 1)] with s hsm
        have hds : dist (h * s) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hh.le hsm.1.le)]
          exact (mul_le_of_le_one_right hh.le hsm.2).trans_lt hhδ
        exact (hδbound hds).le
      _ < ε := by rw [lintegral_const, hν, mul_one]; exact hηε
  have hpow := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hmass
  simpa only [Function.comp_def, ← eLpNorm_two, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using hpow

end Mo261794

namespace Mo261794

section
variable {E : Type*} [NormedAddCommGroup E]

lemma zero_extension [NormedSpace ℝ E] {T : ℝ} {v : ℝ → E} (hv : MemLp v 2 (volume.restrict (Ioo 0 T))) :
    ∃ g : ℝ → E, StronglyMeasurable g ∧ MemLp g 2 volume ∧ Integrable g volume ∧
      g =ᵐ[volume] (Ioo 0 T).indicator v := by
  let I := Ioo (0 : ℝ) T
  let v₀ := I.indicator v
  have hv₀ : MemLp v₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hv
  let g := hv₀.aestronglyMeasurable.mk v₀
  have hg₀ : g =ᵐ[volume] v₀ := hv₀.aestronglyMeasurable.ae_eq_mk.symm
  let : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]
    dsimp [I]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hv_int : Integrable v (volume.restrict I) := hv.integrable (by norm_num)
  exact ⟨g, hv₀.aestronglyMeasurable.stronglyMeasurable_mk, (memLp_congr_ae hg₀).mpr hv₀,
    (IntegrableOn.integrable_indicator (s := I) hv_int measurableSet_Ioo).congr hg₀.symm, hg₀⟩

lemma extension_eq_on_interval {T : ℝ} {v g : ℝ → E}
    (hg : g =ᵐ[volume] (Ioo 0 T).indicator v) :
    g =ᵐ[volume.restrict (Ioo 0 T)] v := by
  filter_upwards [ae_mono Measure.restrict_le_self hg,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 T) measurableSet_Ioo] with t h₁ h₂
  exact h₁.trans (indicator_of_mem h₂ v)

variable [NormedSpace ℝ E]

lemma extension_integral_tail {T : ℝ} {v g : ℝ → E}
    (hg : g =ᵐ[volume] (Ioo 0 T).indicator v) (b : ℝ) (hb : T ≤ b) :
    (∫ s in T..b, g s) = 0 := by
  rw [intervalIntegral.integral_of_le hb]
  have hzero : g =ᵐ[volume.restrict (Ioc T b)] (fun _ => 0) := by
    filter_upwards [ae_mono Measure.restrict_le_self hg,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc T b) measurableSet_Ioc] with s hs hsm
    exact hs.trans (indicator_of_notMem (fun hI : s ∈ Ioo 0 T => (lt_asymm hI.2 hsm.1)) v)
  rw [integral_congr_ae hzero, integral_zero]

-- The zero tail makes the primitive constant past the right endpoint.
lemma capped_increment {T : ℝ} (hT : 0 < T) {U v g : ℝ → E}
    (hg : Integrable g volume) (hg₀ : g =ᵐ[volume] (Ioo 0 T).indicator v)
    (hprim : ∀ t ∈ Icc 0 T, U t = U 0 + ∫ s in 0..t, g s)
    {h t : ℝ} (hh : 0 < h) (ht : t ∈ Ioo 0 T) :
    U (min (t + h) T) - U t = ∫ s in t..t + h, g s := by
  have hmin : min (t + h) T ∈ Icc 0 T :=
    ⟨le_min (by linarith [ht.1]) hT.le, min_le_right _ _⟩
  have hcut : (∫ s in 0..min (t + h) T, g s) = ∫ s in 0..t + h, g s := by
    rcases le_total (t + h) T with hl | hl
    · rw [min_eq_left hl]
    · rw [min_eq_right hl]
      simpa only [extension_integral_tail hg₀ (t + h) hl, add_zero] using
        intervalIntegral.integral_add_adjacent_intervals
          (f := g) (a := 0) (b := T) (c := t + h) hg.intervalIntegrable hg.intervalIntegrable
  rw [hprim _ hmin, hprim _ (Ioo_subset_Icc_self ht), hcut,
    ← intervalIntegral.integral_add_adjacent_intervals
      (f := g) (a := 0) (b := t) (c := t + h) hg.intervalIntegrable hg.intervalIntegrable]
  abel

variable [CompleteSpace E]

lemma capped_quotient_tendsto {T : ℝ} (hT : 0 < T) {U v g : ℝ → E}
    (hg_meas : StronglyMeasurable g) (hg : MemLp g 2 volume)
    (hg_int : Integrable g volume) (hg₀ : g =ᵐ[volume] (Ioo 0 T).indicator v)
    (hprim : ∀ t ∈ Icc 0 T, U t = U 0 + ∫ s in 0..t, g s) :
    Tendsto (fun h : ℝ => eLpNorm (fun t => h⁻¹ • (U (min (t + h) T) - U t) - v t)
      2 (volume.restrict (Ioo 0 T))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hgv := extension_eq_on_interval hg₀
  have hlim := forward_average_tendsto hg hg_meas
  apply tendsto_order.mpr
  refine ⟨fun a ha => False.elim (not_lt_zero ha), ?_⟩
  intro ε hε
  have he := (tendsto_order.mp hlim).2 ε hε
  have hpos : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), 0 < h := self_mem_nhdsWithin
  filter_upwards [he, hpos] with h hhε hh
  refine lt_of_le_of_lt ?_ hhε
  calc
    _ = eLpNorm (fun t => ∫ s in (0 : ℝ)..1, g (t + h * s) - g t) 2
        (volume.restrict (Ioo 0 T)) := by
      apply eLpNorm_congr_ae
      filter_upwards [hgv, ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 T) measurableSet_Ioo]
        with t ht hmem
      rw [capped_increment hT hg_int hg₀ hprim hh hmem, forward_average_eq hg hh t, ht]
    _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self

end
end Mo261794

open OMA.S_mo_261794 Mo261794

theorem OMA.solution : type_of% @OMA.S_mo_261794.main := by
  intro V H _ _ _ _ _ _ _ i _ _ T hT w u v _ hv hu _ hw
  obtain ⟨g, hgm, hg, hg_int, hg₀⟩ := zero_extension (E := V →L[ℝ] ℝ) hv
  have hgv := extension_eq_on_interval hg₀
  have hprim := pivot_primitive i hT hu hg_int hgv hw
  exact capped_quotient_tendsto (U := fun t => pivot i (u t)) hT hgm hg hg_int hg₀ hprim
