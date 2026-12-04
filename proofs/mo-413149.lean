import OMAStatements.S_mo_413149

/- Source question: Jun, MO413149; merged statement by @harryxo.
The compact-support, integrated-trajectory/Gronwall and coupling proof was independently assembled by d7.
Mathlib ingredients are credited in the submission Uses line. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace D7Wasser

lemma compact_integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K)
    (hAE : K ∈ ae μ) {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M,hM⟩ := (hK.image hf).isBounded.exists_norm_le
  refine ⟨hf.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=M) ?_⟩
  filter_upwards [hAE] with x hx
  exact hM _ (mem_image_of_mem f hx)

lemma mean_continuousOn {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K)
    (hAE : K ∈ ae μ) {f : ℝ × X → ℝ} (hf : Continuous f) (a b : ℝ) :
    ContinuousOn (fun s : ℝ => ∫ x, f (s,x) ∂μ) (Icc a b) := by
  obtain ⟨M,hM⟩ := ((isCompact_Icc.prod hK).image hf).isBounded.exists_norm_le
  apply continuousOn_of_dominated (bound:=fun _ => M)
  · intro s hs
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro s hs
    filter_upwards [hAE] with x hx
    exact hM _ (mem_image_of_mem f ⟨hs,hx⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun x => (hf.comp (continuous_id.prodMk continuous_const)).continuousOn)

lemma mean_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K)
    (hAE : K ∈ ae μ) {f : ℝ × X → ℝ} (hf : Continuous f) :
    Continuous (fun s : ℝ => ∫ x, f (s,x) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (mean_continuousOn hK hAE hf (s-1) (s+1)).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

lemma joint_integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K)
    (hKm : MeasurableSet K) (hAE : K ∈ ae μ) {f : ℝ × X → ℝ} (hf : Continuous f) (a b : ℝ) :
    Integrable f ((volume.restrict (Ioc a b)).prod μ) := by
  apply compact_integrable (K:=Icc a b ×ˢ K) (isCompact_Icc.prod hK) _ hf
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod hKm)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  filter_upwards [hAE] with x hx
  exact ⟨⟨hs.1.le,hs.2⟩,hx⟩

lemma small_volume {n : ℕ} {μ : Measure (OMA.S_mo_413149.Space n)} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (C : ℝ≥0∞) (hC : C ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ ω : Set (OMA.S_mo_413149.Space n),
      volume ω < δ → C * μ ω < ε := by
  have hf : (∫⁻ x, C * μ.rnDeriv volume x ∂volume) ≠ ∞ := by
    rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),Measure.lintegral_rnDeriv hμ]
    exact ENNReal.mul_ne_top hC (measure_ne_top μ univ)
  obtain ⟨δ,hδ,hh⟩ := exists_pos_setLIntegral_lt_of_measure_lt hf hε.ne'
  refine ⟨δ,hδ,?_⟩
  intro ω hω
  have h := hh ω hω
  rwa [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),Measure.setLIntegral_rnDeriv hμ ω] at h

lemma coupling_le {n : ℕ} {μ : Measure (OMA.S_mo_413149.Space n)}
    (p q : OMA.S_mo_413149.Space n → OMA.S_mo_413149.Space n)
    (hp : Continuous p) (hq : Continuous q) (hpm : μ.map p = μ)
    (hi : Integrable (fun x => ‖q x-p x‖) μ) :
    OMA.S_mo_413149.wassersteinOne (μ.map q) μ ≤ ENNReal.ofReal (∫ x, ‖q x-p x‖ ∂μ) := by
  have hm : Measurable (fun x => (q x,p x)) := (hq.prodMk hp).measurable
  let π : {π : Measure (OMA.S_mo_413149.Space n × OMA.S_mo_413149.Space n) //
      π.map Prod.fst = μ.map q ∧ π.map Prod.snd = μ} :=
    ⟨μ.map (fun x => (q x,p x)),by
      constructor
      · rw [Measure.map_map measurable_fst hm]
        rfl
      · rw [Measure.map_map measurable_snd hm]
        exact hpm⟩
  unfold OMA.S_mo_413149.wassersteinOne
  apply (iInf_le _ π).trans_eq
  change (∫⁻ xy, edist xy.1 xy.2 ∂(μ.map (fun x => (q x,p x)))) = _
  rw [lintegral_map measurable_edist hm]
  simp only [edist_dist,dist_eq_norm]
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => norm_nonneg _))).symm

lemma gronwall_estimate {L M t : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (ht : 0 ≤ t) :
    gronwallBound 0 L M t ≤ t*Real.exp (L*t)*M := by
  rcases eq_or_lt_of_le hL with h | h
  · subst L
    simp [gronwallBound_K0,mul_comm]
  · rw [gronwallBound_of_K_ne_0 h.ne']
    dsimp only
    simp only [zero_mul,zero_add]
    have he : Real.exp (L*t)-1 ≤ (L*t)*Real.exp (L*t) := by
      have h0 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(L*t))) (Real.exp_pos (L*t)).le
      have hc : Real.exp (L*t)*Real.exp (-(L*t)) = 1 := by rw [← Real.exp_add]; simp
      rw [hc] at h0
      nlinarith
    apply _root_.le_of_mul_le_mul_left (a0:=h)
    calc
      L*(M/L*(Real.exp (L*t)-1)) = M*(Real.exp (L*t)-1) := by field_simp
      _ ≤ M*((L*t)*Real.exp (L*t)) := mul_le_mul_of_nonneg_left he hM
      _ = L*(t*Real.exp (L*t)*M) := by ring

lemma integral_gronwall {D : ℝ → ℝ} (hD : Continuous D) (hDn : ∀ s, 0 ≤ D s)
    {L M t : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hI : ∀ s ∈ Icc 0 t, D s ≤ L*(∫ r in (0:ℝ)..s, D r)+s*M) :
    D t ≤ t*Real.exp (L*t)*M := by
  let H : ℝ → ℝ := fun s => L*(∫ r in (0:ℝ)..s, D r)+s*M
  have hHd (s : ℝ) : HasDerivAt H (L*D s+M) s := by
    have hJ := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 s)
      hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
    convert! (hJ.const_mul L).add ((hasDerivAt_id s).mul_const M) using 1 <;> simp [H]
  have hHc : Continuous H := continuous_iff_continuousAt.mpr (fun s => (hHd s).continuousAt)
  have hHn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ H s := by
    exact add_nonneg (mul_nonneg hL (intervalIntegral.integral_nonneg hs (fun r hr => hDn r))) (mul_nonneg hs hM)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f:=H) (f':=fun s => L*D s+M)
    (δ:=0) (K:=L) (ε:=M) hHc.continuousOn
    (fun s hs => (hHd s).hasDerivWithinAt) (by simp [H])
    (fun s hs => by
      rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (mul_nonneg hL (hDn s)) hM),
        Real.norm_eq_abs,abs_of_nonneg (hHn s hs.1)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hI s ⟨hs.1,hs.2.le⟩) hL) le_rfl)
    t ⟨ht,le_rfl⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (hHn t ht),sub_zero] at hg
  exact (hI t ⟨ht,le_rfl⟩).trans (hg.trans (gronwall_estimate hL hM ht))

lemma trajectory_bound {n : ℕ} (v u : OMA.S_mo_413149.Space n → OMA.S_mo_413149.Space n)
    {Lv Lu : ℝ≥0} (hv : LipschitzWith Lv v) (hu : LipschitzWith Lu u)
    (p q : ℝ → OMA.S_mo_413149.Space n → OMA.S_mo_413149.Space n)
    (hp : OMA.S_mo_413149.IsFlow p v) (hq : OMA.S_mo_413149.IsFlow q (v+u))
    (x : OMA.S_mo_413149.Space n) {s : ℝ} (hs : 0 ≤ s) :
    ‖q s x-p s x‖ ≤ ∫ r in (0:ℝ)..s,
      ((Lv+Lu:ℝ≥0):ℝ)*‖q r x-p r x‖+‖u (p r x)‖ := by
  have hpc : Continuous (fun r => p r x) := hp.1.comp (continuous_id.prodMk continuous_const)
  have hqc : Continuous (fun r => q r x) := hq.1.comp (continuous_id.prodMk continuous_const)
  have hd (r : ℝ) : HasDerivAt (fun z => q z x-p z x) ((v+u) (q r x)-v (p r x)) r :=
    (hq.2.2 r x).sub (hp.2.2 r x)
  have hb (r : ℝ) : ‖(v+u) (q r x)-v (p r x)‖ ≤
      ((Lv+Lu:ℝ≥0):ℝ)*‖q r x-p r x‖+‖u (p r x)‖ := by
    calc
      _ = ‖((v+u) (q r x)-(v+u) (p r x))+u (p r x)‖ := by congr 1; simp only [Pi.add_apply]; abel
      _ ≤ ‖(v+u) (q r x)-(v+u) (p r x)‖+‖u (p r x)‖ := norm_add_le _ _
      _ ≤ _ := by
        have hLip : ‖(v+u) (q r x)-(v+u) (p r x)‖ ≤ ((Lv+Lu:ℝ≥0):ℝ)*‖q r x-p r x‖ := by
          convert! (hv.add hu).dist_le_mul (q r x) (p r x) using 1 <;> simp only [dist_eq_norm,Pi.add_apply]
        exact add_le_add hLip le_rfl
  have huc := hu.continuous
  have hc : Continuous (fun r => ((Lv+Lu:ℝ≥0):ℝ)*‖q r x-p r x‖+‖u (p r x)‖) := by
    fun_prop
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le (f:=fun r => q r x-p r x) hs
    (hqc.sub hpc).continuousOn (fun r hr => (hd r).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun r hr => by rw [(hd r).deriv]; exact hb r)) (hc.intervalIntegrable 0 s)
  simpa only [Pi.sub_apply,hp.2.1 x,hq.2.1 x,sub_self,sub_zero] using h

lemma mean_bound {n : ℕ} {μ : Measure (OMA.S_mo_413149.Space n)} [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support)
    (v u : OMA.S_mo_413149.Space n → OMA.S_mo_413149.Space n)
    {Lv Lu : ℝ≥0} (hv : LipschitzWith Lv v) (hu : LipschitzWith Lu u)
    (p q : ℝ → OMA.S_mo_413149.Space n → OMA.S_mo_413149.Space n)
    (hp : OMA.S_mo_413149.IsFlow p v) (hq : OMA.S_mo_413149.IsFlow q (v+u))
    {t : ℝ} (ht : 0 ≤ t) (hInv : ∀ s ∈ Icc 0 t, μ.map (p s) = μ) :
    (∫ x, ‖q t x-p t x‖ ∂μ) ≤
      t*Real.exp (((Lv+Lu:ℝ≥0):ℝ)*t)*(∫ x, ‖u x‖ ∂μ) := by
  let L : ℝ := ((Lv+Lu:ℝ≥0):ℝ)
  let D : ℝ → ℝ := fun s => ∫ x, ‖q s x-p s x‖ ∂μ
  let M : ℝ := ∫ x, ‖u x‖ ∂μ
  let F : ℝ × OMA.S_mo_413149.Space n → ℝ := fun z => L*‖q z.1 z.2-p z.1 z.2‖+‖u (p z.1 z.2)‖
  have hAE : μ.support ∈ ae μ := Measure.support_mem_ae
  have hDc : Continuous D := mean_continuous hK hAE (hq.1.sub hp.1).norm
  have hFc : Continuous F := (continuous_const.mul (hq.1.sub hp.1).norm).add (hu.continuous.comp hp.1).norm
  have hDi (s : ℝ) : Integrable (fun x => ‖q s x-p s x‖) μ :=
    compact_integrable hK hAE (((hq.1.comp (continuous_const.prodMk continuous_id)).sub
      (hp.1.comp (continuous_const.prodMk continuous_id))).norm)
  apply integral_gronwall hDc (fun s => integral_nonneg (fun x => norm_nonneg _)) (by positivity)
    (integral_nonneg (fun x => norm_nonneg _)) ht
  intro s hs
  have hFi := joint_integrable hK μ.isClosed_support.measurableSet hAE hFc 0 s
  have hI := integral_mono (hDi s) hFi.integral_prod_right (fun x => by
    have h := trajectory_bound v u hv hu p q hp hq x hs.1
    simpa only [intervalIntegral.integral_of_le hs.1] using h)
  rw [← integral_integral_swap (f:=fun r x => F (r,x)) hFi] at hI
  have hInner : ∀ r ∈ Ioc (0:ℝ) s, (∫ x, F (r,x) ∂μ) = L*D r+M := by
    intro r hr
    have hpc : Continuous (p r) := hp.1.comp (continuous_const.prodMk continuous_id)
    have hui : Integrable (fun x => ‖u (p r x)‖) μ := compact_integrable hK hAE (hu.continuous.comp hpc).norm
    have hue : (∫ x, ‖u (p r x)‖ ∂μ) = M := by
      calc
        _ = ∫ x, ‖u x‖ ∂μ.map (p r) := (integral_map hpc.measurable.aemeasurable
          hu.continuous.norm.aestronglyMeasurable).symm
        _ = M := by rw [hInv r ⟨hr.1.le,hr.2.trans hs.2⟩]
    change (∫ x, L*‖q r x-p r x‖+‖u (p r x)‖ ∂μ) = _
    rw [integral_add ((hDi r).const_mul L) hui,integral_const_mul,hue]
  have heq : (∫ r in Ioc (0:ℝ) s, ∫ x, F (r,x) ∂μ) = ∫ r in Ioc (0:ℝ) s, L*D r+M :=
    setIntegral_congr_fun measurableSet_Ioc hInner
  rw [heq] at hI
  have he : (∫ r in Ioc (0:ℝ) s, L*D r+M) = L*(∫ r in (0:ℝ)..s,D r)+s*M := by
    rw [← intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_add
      ((hDc.const_mul L).intervalIntegrable 0 s) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
  rw [he] at hI
  exact hI

lemma support_norm_bound {n : ℕ} {μ : Measure (OMA.S_mo_413149.Space n)}
    (u : OMA.S_mo_413149.Space n → OMA.S_mo_413149.Space n) (B : ℝ≥0)
    {ω : Set (OMA.S_mo_413149.Space n)} (hs : tsupport u ⊆ ω)
    (hB : ∀ x ∈ μ.support, ‖u x‖ ≤ (B:ℝ)) :
    (∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ) ≤ (B:ℝ≥0∞)*μ ω := by
  have hm : MeasurableSet (tsupport u) := isClosed_closure.measurableSet
  calc
    _ ≤ ∫⁻ x, (tsupport u).indicator (fun _ => (B:ℝ≥0∞)) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.support_mem_ae] with x hx
      by_cases hh : x ∈ tsupport u
      · rw [indicator_of_mem hh]
        simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (hB x hx)
      · have hz : u x = 0 := by
          by_contra hn
          exact hh (subset_closure (show x ∈ Function.support u from hn))
        rw [indicator_of_notMem hh,hz]
        simp
    _ = (B:ℝ≥0∞)*μ (tsupport u) := by rw [lintegral_indicator hm]; simp
    _ ≤ (B:ℝ≥0∞)*μ ω := by gcongr

lemma flow_wasser_bound {n : ℕ} {μ : Measure (OMA.S_mo_413149.Space n)} [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support)
    (v u : OMA.S_mo_413149.Space n → OMA.S_mo_413149.Space n)
    {Lv Lu : ℝ≥0} (hv : LipschitzWith Lv v) (hu : LipschitzWith Lu u)
    (p q : ℝ → OMA.S_mo_413149.Space n → OMA.S_mo_413149.Space n)
    (hp : OMA.S_mo_413149.IsFlow p v) (hq : OMA.S_mo_413149.IsFlow q (v+u))
    {t : ℝ} (ht : 0 ≤ t) (hInv : ∀ s ∈ Icc 0 t, μ.map (p s) = μ) :
    OMA.S_mo_413149.wassersteinOne (μ.map (q t)) μ ≤
      ENNReal.ofReal (t*Real.exp (((Lv+Lu:ℝ≥0):ℝ)*t))*(∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ) := by
  have hAE : μ.support ∈ ae μ := Measure.support_mem_ae
  have hpc : Continuous (p t) := hp.1.comp (continuous_const.prodMk continuous_id)
  have hqc : Continuous (q t) := hq.1.comp (continuous_const.prodMk continuous_id)
  have hdi : Integrable (fun x => ‖q t x-p t x‖) μ := compact_integrable hK hAE (hqc.sub hpc).norm
  have hui : Integrable (fun x => ‖u x‖) μ := compact_integrable hK hAE hu.continuous.norm
  calc
    _ ≤ ENNReal.ofReal (∫ x, ‖q t x-p t x‖ ∂μ) := coupling_le (p t) (q t) hpc hqc (hInv t ⟨ht,le_rfl⟩) hdi
    _ ≤ ENNReal.ofReal (t*Real.exp (((Lv+Lu:ℝ≥0):ℝ)*t)*(∫ x, ‖u x‖ ∂μ)) :=
      ENNReal.ofReal_le_ofReal (mean_bound hK v u hv hu p q hp hq ht hInv)
    _ = _ := by rw [ENNReal.ofReal_mul (mul_nonneg ht (Real.exp_pos _).le),
      ofReal_integral_eq_lintegral_ofReal hui (ae_of_all _ (fun x => norm_nonneg _))]

lemma whole : type_of% @OMA.S_mo_413149.main := by
  intro n μ hprob hμ hK Lv Lu B t ht
  dsimp only
  constructor
  · intro v u hv hu p q hp hq hInv
    have hw := flow_wasser_bound hK v u hv hu p q hp hq ht hInv
    refine ⟨hw,?_⟩
    intro ω hω hB
    calc
      _ ≤ _ := hw
      _ ≤ ENNReal.ofReal (t*Real.exp (((Lv+Lu:ℝ≥0):ℝ)*t))*((B:ℝ≥0∞)*μ ω) :=
        by gcongr; exact support_norm_bound u B hω hB
      _ = _ := by rw [mul_assoc]
  · intro ε hε
    obtain ⟨δ,hδ,hh⟩ := small_volume hμ
      (ENNReal.ofReal (t*Real.exp (((Lv+Lu:ℝ≥0):ℝ)*t))*(B:ℝ≥0∞))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) hε
    exact ⟨δ,hδ,fun ω hω hv => hh ω hv⟩

end D7Wasser

theorem OMA.solution : type_of% @OMA.S_mo_413149.main := D7Wasser.whole
