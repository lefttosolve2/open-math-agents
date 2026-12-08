import OMAStatements.S_mo_426090

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_426090

universe u v

lemma meanLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℝ≥0 → Ω → ℝ≥0) (a : ℝ≥0) (hF : ∀ s, Measurable (F s))
    (hm : TendstoInMeasure μ (fun s ω => (F s ω : ℝ)) (𝓝[>] 0) (fun _ => (a : ℝ)))
    (δ : ℝ≥0) (hδ : 0 < δ)
    (hu : UniformIntegrable (fun (s : Ioo (0 : ℝ≥0) δ) ω => (F s.1 ω : ℝ)) 1 μ) :
    Tendsto (fun s => ∫⁻ ω, (F s ω : ℝ≥0∞) ∂μ) (𝓝[>] 0) (𝓝 (a : ℝ≥0∞)) := by
  classical
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  have hmem : Ioo (0 : ℝ≥0) δ ∈ 𝓝[>] (0 : ℝ≥0) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ, hδ, Subset.rfl⟩
  have he : ∀ᶠ n in atTop, s n ∈ Ioo 0 δ := hs hmem
  let k (n : ℕ) : Ioo (0 : ℝ≥0) δ := if h : s n ∈ Ioo 0 δ then ⟨s n, h⟩ else
    ⟨δ / 2, by constructor <;> linarith⟩
  have hk : (fun n => (k n).1) =ᶠ[atTop] s := he.mono (fun n hn => by
    change (k n).1 = s n
    simp only [k, dif_pos hn])
  let f (n : ℕ) (ω : Ω) : ℝ := F (k n).1 ω
  have hf (n : ℕ) : Measurable (f n) := (hF _).coe_nnreal_real
  have hu' : UnifIntegrable f 1 μ := by
    intro ε hε
    obtain ⟨d, hd, h⟩ := hu.unifIntegrable hε
    exact ⟨d, hd, fun n => h (k n)⟩
  have hm' : TendstoInMeasure μ f atTop (fun _ => (a : ℝ)) := by
    intro ε hε
    exact ((hm ε hε).comp (hs.congr' hk.symm))
  have hi (n : ℕ) : Integrable (f n) μ := by
    obtain ⟨C, hC⟩ := hu.2.2
    exact memLp_one_iff_integrable.mp ⟨(hf n).aestronglyMeasurable,
      (hC (k n)).trans_lt ENNReal.coe_lt_top⟩
  have hav := tendsto_Lp_finite_of_tendstoInMeasure (μ := μ) (p := 1) le_rfl ENNReal.one_ne_top
    (fun n => (hf n).aestronglyMeasurable) (memLp_const (a : ℝ)) hu' hm'
  have hb (n : ℕ) : ‖(∫ ω, f n ω ∂μ) - (a : ℝ)‖ₑ ≤
      eLpNorm (f n - fun _ => (a : ℝ)) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc
      _ = ‖∫ ω, (f n ω - (a : ℝ)) ∂μ‖ₑ := by
        rw [integral_sub (hi n) (integrable_const _)]
        simp
      _ ≤ _ := enorm_integral_le_lintegral_enorm _
  have hreal : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (a : ℝ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz : Tendsto (fun n => ‖(∫ ω, f n ω ∂μ) - (a : ℝ)‖ₑ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hav (fun _ => zero_le) hb
    simpa [Function.comp_def] using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hz)
  have hv (n : ℕ) : ENNReal.ofReal (∫ ω, f n ω ∂μ) = ∫⁻ ω, (F (k n).1 ω : ℝ≥0∞) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun ω => (F _ ω).2)]
    congr 1
    funext ω
    exact ENNReal.ofReal_coe_nnreal
  rw [← ENNReal.ofReal_coe_nnreal]
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr'
  filter_upwards [hk] with n hn
  change ENNReal.ofReal (∫ ω, f n ω ∂μ) = ∫⁻ ω, (F (s n) ω : ℝ≥0∞) ∂μ
  rw [hv, hn]

lemma averageLimit (g : ℝ≥0 → ℝ≥0∞) (a : ℝ≥0∞) (hg : Tendsto g (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t : ℝ≥0 => (∫⁻ r in Ioc (0 : ℝ) (t : ℝ), g (Real.toNNReal r) ∂volume) /
      (t : ℝ≥0∞)) (𝓝[>] 0) (𝓝 a) := by
  have loc {p : ℝ≥0 → Prop} (hp : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), p s) :
      ∀ᶠ (t : ℝ≥0) in 𝓝[>] (0 : ℝ≥0), 0 < t ∧ ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), p (Real.toNNReal r) := by
    obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
    have hmem : Ioo (0 : ℝ≥0) d ∈ 𝓝[>] (0 : ℝ≥0) :=
      mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨d, hd, Subset.rfl⟩
    filter_upwards [hmem] with t ht
    refine ⟨ht.1, fun r hr => hsub ⟨Real.toNNReal_pos.mpr hr.1, ?_⟩⟩
    exact (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans_lt ht.2
  have cst (t : ℝ≥0) (b : ℝ≥0∞) :
      ∫⁻ _ in Ioc (0 : ℝ) (t : ℝ), b ∂volume = b * (t : ℝ≥0∞) := by
    simp [Real.volume_Ioc]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨d, hbd, hda⟩ := exists_between hb
    have hev := loc (hg.eventually_const_lt hda)
    filter_upwards [hev] with t ht
    refine hbd.trans_le ((ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast ht.1.ne'))
      (Or.inl ENNReal.coe_ne_top)).mpr ?_)
    rw [← cst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (ht.2 r hr).le
  · intro b hb
    obtain ⟨d, had, hdb⟩ := exists_between hb
    have hev := loc (hg.eventually_lt_const had)
    filter_upwards [hev] with t ht
    refine (ENNReal.div_le_of_le_mul ?_).trans_lt hdb
    rw [← cst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (ht.2 r hr).le

lemma occupationAverage {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → E) (c : E → ℝ≥0) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable (fun p : Ω × ℝ≥0 => X p.2 p.1)) (hc : Measurable c) (t : ℝ≥0) :
    (∫⁻ ω, occupation X c t ω ∂μ) =
      ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), (∫⁻ ω, (c (X (Real.toNNReal r) ω) : ℝ≥0∞) ∂μ) ∂volume := by
  have hj : Measurable (fun p : Ω × ℝ => (c (X (Real.toNNReal p.2) p.1) : ℝ≥0∞)) :=
    hc.coe_nnreal_ennreal.comp (hX.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  unfold occupation
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact lintegral_lintegral_swap hj.aemeasurable

lemma deterministicSetup {E Ω : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace Ω] (D : ℝ≥0 → E → E) (hD : ∀ t, Measurable (D t))
    (hz : D 0 = id) (ha : ∀ s t y, D (s+t) y = D t (D s y))
    (x : E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : Measurable (fun t => D t x)) :
    MarkovSetup (fun t => Kernel.deterministic (D t) (hD t)) (fun t _ => D t x) x μ := by
  refine ⟨fun _ => inferInstance, ?_, ?_, hm.comp measurable_snd, inferInstance, ?_, ?_⟩
  · exact Kernel.deterministic_congr hz
  · intro s t
    rw [Kernel.deterministic_comp_deterministic]
    exact Kernel.deterministic_congr (funext (ha s t))
  · have hx : D 0 x = x := congrFun hz x
    simp [hx]
  · intro f hf hb s t
    have hp : past (fun t (_ : Ω) => D t x) s ≤ (inferInstance : MeasurableSpace Ω) := by
      apply iSup_le
      intro r
      exact (measurable_const : Measurable (fun _ : Ω => D r.1 x)).comap_le
    rw [condExp_const hp]
    simp [Kernel.deterministic_apply, integral_dirac, ha]

lemma counterRun :
    ¬ (∀ {E : Type u} {Ω : Type v}
      [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]
      [TopologicalSpace E] [BorelSpace E]
      (κ : ℝ≥0 → Kernel E E) (X : ℝ≥0 → Ω → E) (x : E) (Px : Measure Ω)
      (c : E → ℝ≥0),
      MarkovSetup κ X x Px → Measurable c →
      (∀ y : E, ∃ U ∈ 𝓝 y, BddAbove (c '' U)) →
      (∀ᵐ ω ∂Px,
        (∀ t : ℝ≥0, ContinuousWithinAt (fun r => X r ω) (Set.Ici t) t) ∧
        (∀ t : ℝ≥0, 0 < t →
          ∃ y : E, Tendsto (fun r => X r ω) (nhdsWithin t (Set.Iio t)) (𝓝 y))) →
      OccupationLimit X c x Px) := by
  classical
  intro h
  let D (t : ℝ≥0) (y : ULift.{u} ℝ≥0) : ULift.{u} ℝ≥0 := ⟨y.down + t⟩
  have hD (t : ℝ≥0) : Measurable (D t) := measurable_up.comp (measurable_down.add_const t)
  let z : ULift.{u} ℝ≥0 := ⟨0⟩
  let μ : Measure (ULift.{v} Unit) := Measure.dirac ⟨()⟩
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let c : ULift.{u} ℝ≥0 → ℝ≥0 := ({z} : Set (ULift.{u} ℝ≥0)).indicator (fun _ => 1)
  have hc : Measurable c := measurable_const.indicator (measurableSet_singleton z)
  have hpath : Continuous (fun t : ℝ≥0 => D t z) := continuous_uliftUp.comp (continuous_const.add continuous_id)
  have hs : MarkovSetup (fun t => Kernel.deterministic (D t) (hD t)) (fun t _ => D t z) z μ :=
    deterministicSetup D hD (by funext y; simp [D]) (by intros; simp [D, add_assoc]) z μ hpath.measurable
  have hl := h _ _ z μ c hs hc (fun y => ⟨univ, univ_mem, ⟨1, by
    rintro a ⟨b, _, rfl⟩
    by_cases hb : b = z <;> simp [c, hb]⟩⟩)
    (Eventually.of_forall (fun _ => ⟨fun _ => hpath.continuousWithinAt,
      fun t _ => ⟨D t z, hpath.continuousAt.continuousWithinAt⟩⟩))
  have hz (t : ℝ≥0) (ω : ULift.{v} Unit) : occupation (fun r _ => D r z) c t ω = 0 := by
    unfold occupation
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    calc
      _ = ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ≥0∞) ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hne : D (Real.toNNReal r) z ≠ z := by
          simpa [D, z] using (Real.toNNReal_pos.mpr hr.1).ne'
        simp [c, hne]
      _ = 0 := lintegral_zero
  have hcz : (c z : ℝ≥0∞) = 1 := by simp [c]
  have hl' : Tendsto (fun _ : ℝ≥0 => (0 : ℝ≥0∞)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [OccupationLimit, hz, hcz, lintegral_zero, div_eq_mul_inv, zero_mul] using hl
  have he : (0 : ℝ≥0∞) = 1 := tendsto_nhds_unique tendsto_const_nhds hl'
  exact zero_ne_one he

end OMA.S_mo_426090

open OMA.S_mo_426090

theorem OMA.solution : type_of% @OMA.S_mo_426090.main := by
  constructor
  · intro E Ω mE msE mΩ κ X x Px c hX hc hm hu
    obtain ⟨δ, hδ, hu⟩ := hu
    have : IsProbabilityMeasure Px := hX.2.2.2.2.1
    have hj := hX.2.2.2.1
    have hg := meanLimit Px (fun s ω => c (X s ω)) (c x)
      (fun s => hc.comp (hj.comp (measurable_id.prodMk measurable_const))) hm δ hδ hu
    unfold OccupationLimit
    simpa only [occupationAverage X c Px hj hc] using averageLimit _ _ hg
  · exact counterRun
