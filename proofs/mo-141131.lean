import OMAStatements.S_mo_141131

open MeasureTheory Set Filter Topology TopologicalSpace MulAction
open scoped ENNReal Pointwise
namespace OMA_Helpers

private theorem eq_of_rat_cuts {a b : ℝ} (h : ∀ q : ℚ, (a ≤ q ↔ b ≤ q)) : a = b := by
  apply le_antisymm
  · by_contra! hab
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hab
    exact hq'.not_ge ((h q).mpr hq.le)
  · by_contra! hab
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hab
    exact hq'.not_ge ((h q).mp hq.le)

private theorem closest_fixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hc : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) :
    ∃ x ∈ C, ∀ T : E →ₗᵢ[ℝ] E, MapsTo T C C → T x = x := by
  obtain ⟨x, hx, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hc hclosed.isComplete hconv (0 : E)
  refine ⟨x, hx, fun T hmap => ?_⟩
  have hsame : ‖(0 : E) - T x‖ = ⨅ w : C, ‖(0 : E) - (w : E)‖ := by
    simpa using hmin
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hconv hx).mp hmin (T x) (hmap hx)
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hconv (hmap hx)).mp hsame x hx
  have hm : inner ℝ (T x - x) (T x - x) ≤ 0 := by
    simp only [zero_sub, inner_neg_left, inner_sub_right] at h1 h2
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hm)

section
variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] (ν : Measure X) [IsProbabilityMeasure ν]
  [SMulInvariantMeasure G X ν]

private def tests (G : Type*) [Group G] [MulAction G X] (s : Set X) : Set (Lp ℝ 2 ν) :=
  {u | ∃ f : X → ℝ, u =ᵐ[ν] f ∧ Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
    ∀ (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ],
      (∫ x, f x ∂μ) = μ.real s}

omit [IsProbabilityMeasure ν] in
private theorem tests_convex (G : Type*) [Group G] [MulAction G X] (s : Set X) :
    Convex ℝ (tests ν G s) := by
  rintro u ⟨f, hu, hf, bf, if'⟩ v ⟨g, hv, hg, bg, ig⟩ a b ha hb hab
  refine ⟨fun x => a • f x + b • g x, ?_, (hf.const_smul a).add (hg.const_smul b), ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v,
      hu, hv] with x h h₁ h₂ h₃ h₄
    simp only [h, Pi.add_apply, h₁, h₂, Pi.smul_apply, h₃, h₄]
  · intro x
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_of_le_one_right ha (bf x))
      (mul_le_of_le_one_right hb (bg x))).trans hab.le
  · intro μ _ _
    have hf' : Integrable f μ :=
      (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall bf)
    have hg' : Integrable g μ :=
      (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (Eventually.of_forall bg)
    erw [integral_add (hf'.smul a) (hg'.smul b)]
    simp only [Pi.smul_apply, integral_smul,
      if' μ, ig μ, ← add_smul, hab, one_smul]

omit [IsProbabilityMeasure ν] in
private theorem tests_map (g : G) (s : Set X) :
    MapsTo (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_smul g ν))
      (tests ν G s) (tests ν G s) := by
  rintro u ⟨f, hu, hf, bf, hi⟩
  refine ⟨fun x => f (g • x), ?_, hf.comp (measurable_const_smul g), fun x => bf _, ?_⟩
  · exact (Lp.coeFn_compMeasurePreserving u (measurePreserving_smul g ν)).trans
      ((measurePreserving_smul g ν).quasiMeasurePreserving.ae_eq hu)
  · intro μ _ _
    exact ((measurePreserving_smul g μ).integral_comp
      (MeasurableEquiv.smul g).measurableEmbedding f).trans (hi μ)

omit [MeasurableConstSMul G X] [SMulInvariantMeasure G X ν] in
private theorem invariant_const [ErgodicSMul G X ν] (f : Lp ℝ 2 ν)
    (h : ∀ g : G, (fun x => f (g • x)) =ᵐ[ν] f) :
    ∃ c : ℝ, f =ᵐ[ν] fun _ => c := by
  have hb (q : ℚ) : ∃ p : Prop, ∀ᵐ x ∂ν, (f x ≤ q) ↔ p := by
    have hc : EventuallyConst {x | f x ≤ q} (ae ν) := by
      apply ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G)
        (measurableSet_le (Lp.stronglyMeasurable f).measurable measurable_const)
      intro g
      filter_upwards [h g] with x hx
      exact propext (by change f (g • x) ≤ q ↔ f x ≤ q; rw [hx])
    obtain he | he := eventuallyConst_set.mp hc
    · exact ⟨True, he.mono fun x hx => iff_true_intro hx⟩
    · exact ⟨False, he.mono fun x hx => iff_false_intro hx⟩
  choose p hp using hb
  obtain ⟨x, hx⟩ := (ae_all_iff.mpr hp).exists
  exact ⟨f x, (ae_all_iff.mpr hp).mono fun y hy =>
    eq_of_rat_cuts fun q => (hy q).trans (hx q).symm⟩

private theorem test_limit (G : Type*) [Group G] [MulAction G X] [MeasurableConstSMul G X]
    [ErgodicSMul G X ν] {s : Set X} (hs : MeasurableSet s) :
    ∃ p : X → Prop, MeasurableSet {x | p x} ∧ (∀ᵐ x ∂ν, p x) ∧
      ∀ (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ],
        (∀ᵐ x ∂μ, p x) → μ s = ν s := by
  have hn : (tests ν G s).Nonempty := by
    have hi := memLp_indicator_const (μ := ν) 2 hs (1 : ℝ) (Or.inr (measure_ne_top ν s))
    refine ⟨_, _, hi.coeFn_toLp, measurable_const.indicator hs, fun x => ?_, fun μ _ _ => ?_⟩
    · simpa using norm_indicator_le_norm_self (s := s) (fun _ : X => (1 : ℝ)) x
    · exact integral_indicator_one hs
  obtain ⟨u, hu, hfix⟩ := closest_fixed hn.closure isClosed_closure (tests_convex ν G s).closure
  obtain ⟨c, hc⟩ := invariant_const (G := G) ν u (by
    intro g
    let T := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ (measurePreserving_smul g ν)
    have ht : T u = u := hfix T ((tests_map ν g s).closure T.continuous)
    exact (Lp.coeFn_compMeasurePreserving u (measurePreserving_smul g ν)).symm.trans
      (show (T u : X → ℝ) =ᵐ[ν] u by rw [ht]))
  obtain ⟨v, hv, hl⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  unfold tests at hv
  simp only [mem_ofPred_eq] at hv
  choose f he hm hb hi using fun n => hv (k n)
  let p := fun x => Tendsto (fun n => f n x) atTop (𝓝 c)
  have hp : ∀ᵐ x ∂ν, p x := by
    filter_upwards [hk, hc, ae_all_iff.mpr he] with x hx hxc hxe
    rw [hxc] at hx
    exact hx.congr hxe
  have hμ (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
      (ha : ∀ᵐ x ∂μ, p x) : μ.real s = c := by
    have ht := tendsto_integral_of_dominated_convergence (μ := μ) (F := f) (f := fun _ => c)
      (fun _ => 1) (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hb n)) ha
    simp only [hi, integral_const, probReal_univ, one_smul] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  exact ⟨p, measurableSet_tendsto (𝓝 c) hm, hp, fun μ _ _ ha =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((hμ μ ha).trans (hμ ν hp).symm)⟩

end

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableSMul₂ G X]

omit [T2Space G] in
private theorem closed_stabilizer (x : X) : IsClosed (stabilizer G x : Set G) := by
  apply isClosed_of_closure_subset
  intro h hh
  have aux (s : Set X) (hs : MeasurableSet s) :
      ∀ᵐ g : G ∂Measure.haar, g⁻¹ • x ∈ s → g⁻¹ • h • x ∈ s := by
    rw [ae_iff]
    by_contra hn
    have hm : MeasurableSet {g : G | ¬ (g⁻¹ • x ∈ s → g⁻¹ • h • x ∈ s)} := by
      simp only [Classical.not_imp]
      exact (hs.preimage (measurable_inv.smul measurable_const)).inter
        (hs.preimage (measurable_inv.smul measurable_const)).compl
    obtain ⟨t, ht, hsub, hp, hf⟩ :=
      Measure.exists_subset_measure_lt_top hm (pos_of_ne_zero hn)
    have htend : Tendsto (fun k : G => h / k) (𝓝 h) (𝓝 1) := by
      simpa [Pi.div_def] using (continuousAt_const (y := h)).div' (continuousAt_id (x := h)) |>.tendsto
    obtain ⟨k, hk, hkx⟩ := mem_closure_iff_nhds.mp hh _ (htend
      (Measure.div_mem_nhds_one_of_haar_pos_ne_top Measure.haar t ht hp hf.ne))
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_div.mp hk
    have he : a⁻¹ • h • x = b⁻¹ • x := by
      have hh' : h = a / b * k := (div_eq_iff_eq_mul.mp hab.symm)
      rw [hh', mul_smul, show k • x = x from hkx, div_eq_mul_inv, mul_smul, inv_smul_smul]
    exact hsub ha (fun _ => he.symm ▸ (Classical.not_imp.mp (hsub hb)).1)
  have he (q : ℚ) : ∀ᵐ g : G ∂Measure.haar,
      embeddingReal X (g⁻¹ • x) ≤ q ↔ embeddingReal X (g⁻¹ • h • x) ≤ q := by
    have hm := (measurableSet_Iic (a := (q : ℝ))).preimage (measurableEmbedding_embeddingReal X).measurable
    filter_upwards [aux _ hm, aux _ hm.compl] with g h₁ h₂
    exact ⟨h₁, fun hy => by_contra fun hn => h₂ hn hy⟩
  obtain ⟨g, hg⟩ := (ae_all_iff.mpr he).exists
  exact smul_left_cancel g⁻¹ ((measurableEmbedding_embeddingReal X).injective
    (eq_of_rat_cuts hg).symm)

private theorem polish (Y : Type*) [TopologicalSpace Y] [LocallyCompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] : PolishSpace Y := by
  have e := OnePoint.isOpenEmbedding_coe (X := Y)
  let K := CompactExhaustion.choice Y
  let f : Y → OnePoint Y := OnePoint.some
  have : SecondCountableTopology (OnePoint Y) := by
    refine IsTopologicalBasis.secondCountableTopology ?_
      (((countable_countableBasis Y).image (image f)).union
        (countable_range fun n => (f '' K n)ᶜ))
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ (⟨u, hu, rfl⟩ | ⟨n, rfl⟩)
      · exact e.isOpenMap _ ((isBasis_countableBasis Y).isOpen hu)
      · exact ((K.isCompact n).image e.continuous).isClosed.isOpen_compl
    · intro a u ha hu
      induction a using OnePoint.rec with
      | infty =>
        obtain ⟨s, hs, hsu⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hu.mem_nhds ha)
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hs.2
        refine ⟨_, Or.inr ⟨n, rfl⟩, by simp [f], ?_⟩
        intro z hz
        induction z using OnePoint.rec with
        | infty => exact ha
        | coe y => exact hsu (Or.inl ⟨y, fun hy => hz ⟨y, hn hy, rfl⟩, rfl⟩)
      | coe y =>
        obtain ⟨s, hs, hy, hsu⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp
          (e.continuous.continuousAt (hu.mem_nhds ha))
        exact ⟨_, Or.inl ⟨s, hs, rfl⟩, ⟨y, hy, rfl⟩, image_subset_iff.mpr hsu⟩
  let := metrizableSpaceMetric (OnePoint Y)
  have := e.isOpen_range.polishSpace
  exact e.toIsEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

private theorem orbit_prob (x : X) (h : OMA.S_mo_141131.IsCofinite (stabilizer G x)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧
      ∀ᵐ y ∂μ, y ∈ orbit G x := by
  have : IsClosed (stabilizer G x : Set G) := closed_stabilizer x
  have : PolishSpace G := polish G
  have : PolishSpace (G ⧸ stabilizer G x) := polish _
  have hm : Measurable (ofQuotientStabilizer G x) := by
    apply measurable_from_quotient.mpr
    exact measurable_id.smul measurable_const
  have hi : Function.Injective (ofQuotientStabilizer G x) :=
    Subtype.val_injective.comp (orbitEquivQuotientStabilizer G x).symm.injective
  unfold OMA.S_mo_141131.IsCofinite at h
  rw [← BorelSpace.measurable_eq (α := G ⧸ stabilizer G x)] at h
  obtain ⟨ρ, hp, hiρ⟩ := h
  refine ⟨_, Measure.isProbabilityMeasure_map (μ := ρ) hm.aemeasurable, ⟨?_⟩,
    (hm.measurableEmbedding hi).ae_map_iff.mpr
      (Eventually.of_forall (ofQuotientStabilizer_mem_orbit G x))⟩
  intro g s hs
  rw [Measure.map_apply hm (hs.preimage (measurable_const_smul g)), Measure.map_apply hm,
    ← measure_preimage_smul ρ g (ofQuotientStabilizer G x ⁻¹' s)]
  · congr 1
    ext z
    simp only [mem_preimage, ofQuotientStabilizer_smul]
  · exact hs

omit [T2Space G] [StandardBorelSpace X] in
private theorem transfer (ν : Measure X) [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν]
    {p : X → Prop} (hp : MeasurableSet {x | p x}) (ha : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ x ∂ν, ∀ (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ],
      (∀ᵐ y ∂μ, y ∈ orbit G x) → ∀ᵐ y ∂μ, p y := by
  have h (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] :
      (∀ᵐ y ∂μ, ∀ᵐ g : G ∂Measure.haar, p (g • y)) ↔ ∀ᵐ y ∂μ, p y := by
    rw [Measure.ae_ae_comm (p := fun y (g : G) => p (g • y))
      (hp.preimage (measurable_snd.smul measurable_fst))]
    constructor
    · intro he
      obtain ⟨g, hg⟩ := he.exists
      simpa using (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae hg
    · exact fun he => Eventually.of_forall fun g =>
        (measurePreserving_smul g μ).quasiMeasurePreserving.ae he
  filter_upwards [(h ν).mpr ha] with x hx
  intro μ _ _ hμ
  apply (h μ).mp
  filter_upwards [hμ] with y hy
  obtain ⟨k, rfl⟩ := hy
  simpa only [mul_smul] using (quasiMeasurePreserving_mul_right Measure.haar k).ae hx

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_141131.main := by
  intro G _ _ _ _ _ _
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro X _ _ ν _ _ _ hinv hco herg
  let e := embeddingReal X
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal X
  have hq (q : ℚ) : ∀ᵐ x ∂ν,
      ∀ (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ],
        (∀ᵐ y ∂μ, y ∈ orbit G x) → μ (e ⁻¹' Iic (q : ℝ)) = ν (e ⁻¹' Iic (q : ℝ)) := by
    obtain ⟨p, hp, ha, h⟩ := test_limit ν G
      ((measurableSet_Iic (a := (q : ℝ))).preimage he.measurable)
    filter_upwards [transfer (G := G) ν hp ha] with x hx
    exact fun μ _ _ hμ => h μ (hx μ hμ)
  obtain ⟨x, hx, h⟩ := (hco.and (ae_all_iff.mpr hq)).exists
  obtain ⟨μ, hprob, hi, ho⟩ := orbit_prob x hx
  have heq : μ = ν := by
    apply he.map_injective
    have := Measure.isProbabilityMeasure_map (μ := μ) he.measurable.aemeasurable
    have := Measure.isProbabilityMeasure_map (μ := ν) he.measurable.aemeasurable
    refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat
      ?_ (by simp)
    intro s hs
    obtain ⟨q, hqs⟩ := mem_iUnion.mp hs
    obtain rfl := mem_singleton_iff.mp hqs
    rw [Measure.map_apply he.measurable measurableSet_Iic,
      Measure.map_apply he.measurable measurableSet_Iic]
    exact h q μ ho
  exact ⟨x, heq ▸ ho⟩
