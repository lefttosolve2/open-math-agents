import OMAStatements.S_mo_372292

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology NNReal

namespace OMA.Rice

lemma energy {n : ℕ} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hg : ContDiff ℝ 1 g)
    (hx : IsIntegralCurveOn x (fun _ y => -gradient g y) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (g ∘ x) (-‖gradient g (x t)‖ ^ 2) (Icc 0 T) t := by
  intro t ht
  have h := (hg.differentiable one_ne_zero (x t)).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  have he : (fderiv ℝ g (x t)) (-gradient g (x t)) = -‖gradient g (x t)‖ ^ 2 := by
    rw [← inner_gradient_left, inner_neg_right, real_inner_self_eq_norm_sq]
  exact he ▸ h

lemma anti {T : ℝ} {f v : ℝ → ℝ} (hv : ∀ t, 0 ≤ v t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (-v t) (Icc 0 T) t) :
    AntitoneOn f (Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun t ht => (hd t ht).continuousWithinAt)
  · rw [interior_Icc]
    intro t ht
    exact (hd t (Ioo_subset_Icc_self ht)).differentiableWithinAt.mono Ioo_subset_Icc_self
  · rw [interior_Icc]
    intro t ht
    rw [(hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.deriv]
    exact neg_nonpos.mpr (hv t)

lemma tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X S : Ω → ℝ} (hX : HasGaussianLaw X P) (hc : ∫ ω, X ω ∂P = 0)
    (hS : S =ᵐ[P] X) {u : ℝ} (hu : 0 < u) :
    P {ω | u < S ω - ∫ η, S η ∂P} ≤
       if variance X P = 0 then 0 else ENNReal.ofReal (Real.exp (-u^2 / (2 * variance X P))) := by
  rw [integral_congr_ae hS, hc]
  simp only [sub_zero]
  have he : {ω | u < S ω} =ᵐ[P] {ω | u < X ω} := by
    filter_upwards [hS] with ω hω
    change (u < S ω) = (u < X ω)
    rw [hω]
  rw [measure_congr he]
  have hmap := hX.map_eq_gaussianReal
  rw [hc] at hmap
  let v : ℝ≥0 := (variance X P).toNNReal
  have hv : (v : ℝ) = variance X P := Real.coe_toNNReal _ (variance_nonneg _ _)
  have hm : HasSubgaussianMGF X v P := by
    constructor
    · intro t
      exact (mgf_pos_iff).1 (by rw [mgf_gaussianReal hmap]; positivity)
    · intro t
      rw [mgf_gaussianReal hmap, zero_mul, zero_add]
  split_ifs with hz
  · have hz' : v = 0 := NNReal.coe_eq_zero.mp (hv.trans hz)
    rw [hz'] at hm
    have h0 := hm.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hn : ∀ᵐ ω ∂P, ¬ u < X ω := by
      filter_upwards [h0] with ω hω
      rw [hω]
      exact not_lt_of_ge hu.le
    exact le_of_eq (by simpa only [not_not] using ae_iff.mp hn)
  · apply (measure_mono (show {ω | u < X ω} ⊆ {ω | u ≤ X ω} from fun _ (h : u < X _) => show u ≤ X _ from h.le)).trans
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    simpa [hv] using ENNReal.ofReal_le_ofReal (hm.measure_ge_le hu.le)

lemma full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Prop}
    (h : ∀ᵐ ω ∂P, p ω) : ∃ s : Set Ω, MeasurableSet s ∧ (∀ᵐ ω ∂P, ω ∈ s) ∧ ∀ ω ∈ s, p ω := by
  obtain ⟨N, hN, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Nᶜ, hm.compl, ?_, ?_⟩
  · apply ae_iff.mpr
    simpa using h0
  · exact fun ω hω => not_not.mp (fun hp => hω (hN hp))

lemma joint {E Ω : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    {g : E → Ω → ℝ} {prop : Ω → Prop}
    (hg : ∀ y, AEMeasurable (g y) P) (hc : ∀ᵐ ω ∂P, Continuous (fun y => g y ω) ∧ prop ω) :
    ∃ s : Set Ω, MeasurableSet s ∧ (∀ᵐ ω ∂P, ω ∈ s) ∧ (∀ ω ∈ s, prop ω) ∧
      Measurable (fun p : E × Ω => s.indicator (g p.1) p.2) := by
  classical
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense E
  let : Countable D := hD.to_subtype
  have hde : ∀ᵐ ω ∂P, ∀ y : D, g y ω = (hg y).mk (g y) ω :=
    ae_all_iff.mpr (fun y => (hg y).ae_eq_mk)
  obtain ⟨s, hs, hsa, hgood⟩ := full (hc.and hde)
  refine ⟨s, hs, hsa, fun ω hw => (hgood ω hw).1.2, ?_⟩
  have hcont (ω : Ω) : Continuous (fun y => s.indicator (g y) ω) := by
    by_cases hw : ω ∈ s
    · simpa only [indicator_of_mem hw] using (hgood ω hw).1.1
    · simp only [indicator_of_notMem hw, continuous_const]
  apply measurable_uncurry_of_continuous_of_measurable hcont
  intro y
  have hy : y ∈ closure D := hd y
  obtain ⟨a, ha, hay⟩ := mem_closure_iff_seq_limit.mp hy
  apply measurable_of_tendsto_metrizable (f := fun i => s.indicator (g (a i)))
  · intro i
    have he : s.indicator (g (a i)) = s.indicator ((hg (a i)).mk (g (a i))) := by
      apply indicator_congr
      intro ω hw
      exact (hgood ω hw).2 ⟨a i, ha i⟩
    rw [he]
    exact (hg _).measurable_mk.indicator hs
  · exact tendsto_pi_nhds.mpr (fun ω => (hcont ω).continuousAt.tendsto.comp hay)

lemma extend_joint {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → Ω → E}
    (hx : Measurable (fun p : Icc (0 : ℝ) T × Ω => x p.1 p.2)) :
    ∃ y : ℝ → Ω → E, Measurable (Function.uncurry y) ∧ ∀ t ∈ Icc 0 T, ∀ ω, y t ω = x t ω := by
  let c : ℝ → Icc (0 : ℝ) T := fun t => ⟨min T (max 0 t), le_min hT (le_max_left ..), min_le_left ..⟩
  have hc : Measurable c := Measurable.subtype_mk (by fun_prop)
  refine ⟨fun t ω => x (c t) ω, hx.comp ((hc.comp measurable_fst).prodMk measurable_snd), ?_⟩
  intro t ht ω
  simp [c, max_eq_right ht.1, min_eq_right ht.2]

lemma speed {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {U v : ℝ → Ω → ℝ}
    (hU : Measurable (Function.uncurry U))
    (hd : ∀ ω t, t ∈ Ioo 0 T → HasDerivAt (fun z => U z ω) (-v t ω) t) :
    Measurable (fun p : ℝ × Ω => (Ioo 0 T).indicator (fun t => v t p.2) p.1) := by
  classical
  let d : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hdt : Tendsto d atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop), ?_⟩
    exact Eventually.of_forall (fun k => by simp [d]; positivity)
  let F (k : ℕ) (p : ℝ × Ω) := (Ioo 0 T).indicator
    (fun t => -((d k)⁻¹ * (U (t + d k) p.2 - U t p.2))) p.1
  apply measurable_of_tendsto_metrizable (f := F)
  · intro k
    change Measurable (((Prod.fst ⁻¹' Ioo 0 T) : Set (ℝ × Ω)).indicator
      (fun p => -((d k)⁻¹ * (U (p.1 + d k) p.2 - U p.1 p.2))))
    have hm : Measurable (fun p : ℝ × Ω => U (p.1 + d k) p.2) :=
      hU.comp ((measurable_fst.add_const _).prodMk measurable_snd)
    exact ((hm.sub hU).const_mul _).neg.indicator (measurable_fst measurableSet_Ioo)
  · apply tendsto_pi_nhds.mpr
    intro p
    by_cases hp : p.1 ∈ Ioo 0 T
    · simpa only [F, indicator_of_mem hp, smul_eq_mul, neg_neg, Function.comp_apply] using
        (((hd p.2 p.1 hp).tendsto_slope_zero.comp hdt).neg)
    · simpa only [F, indicator_of_notMem hp] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

lemma zeros_between {T : ℝ} {f : ℝ → ℝ} (h : AntitoneOn f (Icc 0 T)) {a b : ℝ}
    (ha : a ∈ {t | t ∈ Icc 0 T ∧ f t = 0}) (hb : b ∈ {t | t ∈ Icc 0 T ∧ f t = 0}) :
    Ioo a b ⊆ {t | t ∈ Icc 0 T ∧ f t = 0} := by
  intro t ht
  have htm : t ∈ Icc 0 T := ⟨ha.1.1.trans ht.1.le, ht.2.le.trans hb.1.2⟩
  exact ⟨htm, le_antisymm ((h ha.1 htm ht.1.le).trans_eq ha.2) (hb.2.symm.trans_le (h htm hb.1 ht.2.le))⟩

lemma unique_zero {T : ℝ} {f : ℝ → ℝ} (ha : AntitoneOn f (Icc 0 T))
    (hf : {t | t ∈ Icc 0 T ∧ f t = 0}.Finite) : {t | t ∈ Icc 0 T ∧ f t = 0}.Subsingleton := by
  intro a ha0 b hb0
  rcases lt_trichotomy a b with h | h | h
  · exact ((Ioo_infinite h).not_finite (hf.subset (zeros_between ha ha0 hb0))).elim
  · exact h
  · exact ((Ioo_infinite h).not_finite (hf.subset (zeros_between ha hb0 ha0))).elim

lemma infinite_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
    {U : ℝ → Ω → ℝ} (hU : Measurable (Function.uncurry U))
    (ha : ∀ᵐ ω ∂P, AntitoneOn (fun t => U t ω) (Icc 0 T))
    (hi : 0 < P {ω | {t | t ∈ Icc 0 T ∧ U t ω = 0}.Infinite}) :
    (∫⁻ ω, (↑({t | t ∈ Icc 0 T ∧ U t ω = 0} : Set ℝ).encard : ℝ≥0∞) ∂P) = ⊤ := by
  classical
  let A := {ω | {t | t ∈ Icc 0 T ∧ U t ω = 0}.Infinite}
  let B : Set Ω := ⋃ a : ℚ, ⋃ b : ℚ, {ω | (a : ℝ) ∈ Icc 0 T ∧ (b : ℝ) ∈ Icc 0 T ∧ a < b ∧ U a ω = 0 ∧ U b ω = 0}
  have hB : MeasurableSet B := by
    apply MeasurableSet.iUnion; intro a
    apply MeasurableSet.iUnion; intro b
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((measurableSet_eq_fun (hU.comp (measurable_const.prodMk measurable_id)) measurable_const).inter
       (measurableSet_eq_fun (hU.comp (measurable_const.prodMk measurable_id)) measurable_const))))
  have he : A =ᵐ[P] B := by
    filter_upwards [ha] with ω hw
    apply propext
    change ω ∈ A ↔ ω ∈ B
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, hne⟩ := h.nontrivial
      have aux (a b : ℝ) (ha : a ∈ {t | t ∈ Icc 0 T ∧ U t ω = 0})
          (hb : b ∈ {t | t ∈ Icc 0 T ∧ U t ω = 0}) (hab : a < b) : ω ∈ B := by
        obtain ⟨u, hau, hub⟩ := exists_rat_btwn hab
        obtain ⟨v, huv, hvb⟩ := exists_rat_btwn hub
        have hu := zeros_between hw ha hb ⟨hau,hub⟩
        have hv := zeros_between hw ha hb ⟨hau.trans huv,hvb⟩
        exact mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨v, hu.1, hv.1, by exact_mod_cast huv, hu.2, hv.2⟩⟩
      rcases lt_or_gt_of_ne hne with hh | hh
      · exact aux a b ha hb hh
      · exact aux b a hb ha hh
    · intro h
      obtain ⟨a, h⟩ := mem_iUnion.mp h
      obtain ⟨b, ha, hb, hab, ha0, hb0⟩ := mem_iUnion.mp h
      exact (Set.Ioo_infinite (by exact_mod_cast hab : (a : ℝ) < b)).mono (zeros_between hw ⟨ha,ha0⟩ ⟨hb,hb0⟩)
  have hn : P B ≠ 0 := fun h => hi.ne' ((measure_congr he).trans h)
  apply top_unique
  calc
    ⊤ = ∫⁻ ω, B.indicator (fun _ => ⊤) ω ∂P := by rw [lintegral_indicator_const hB, ENNReal.top_mul hn]
    _ ≤ _ := lintegral_mono_ae (by
      filter_upwards [he] with ω hw
      by_cases h : ω ∈ B
      · have h' : {t | t ∈ Icc 0 T ∧ U t ω = 0}.Infinite := hw.mpr h
        rw [indicator_of_mem h, h'.encard_eq]
        simp
      · simp [indicator_of_notMem h])

lemma atom_free {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} {U : ℝ → Ω → ℝ} (hU : Measurable (Function.uncurry U))
    (huniq : ∀ᵐ ω ∂P, {t | t ∈ Icc 0 T ∧ U t ω = 0}.Subsingleton) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ ω ∂P, U t ω ≠ 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hm : MeasurableSet {p : ℝ × Ω | U p.1 p.2 = 0} := measurableSet_eq_fun hU measurable_const
  apply (Measure.ae_ae_comm hm.compl).mpr
  filter_upwards [huniq] with ω hw
  apply ae_iff.mpr
  simp only [not_not]
  have he : μ {t | U t ω = 0} = volume ({t | U t ω = 0} ∩ Ioo 0 T) :=
    Measure.restrict_apply (measurableSet_eq_fun (hU.comp (measurable_id.prodMk measurable_const)) measurable_const)
  change μ {t | U t ω = 0} = 0
  rw [he]
  apply Set.Subsingleton.measure_zero
  exact hw.anti (fun t ht => ⟨Ioo_subset_Icc_self ht.2, ht.1⟩)

lemma count {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (ha : AntitoneOn f (Icc 0 T)) (hc : ContinuousOn f (Icc 0 T))
    (hu : {t | t ∈ Icc 0 T ∧ f t = 0}.Subsingleton) :
    (↑({t | t ∈ Icc 0 T ∧ f t = 0} : Set ℝ).encard : ℝ≥0∞) =
      {r : ℝ | f T < r ∧ r < f 0}.indicator (fun _ => (1 : ℝ≥0∞)) 0 +
      {r : ℝ | f 0 = r}.indicator (fun _ => (1 : ℝ≥0∞)) 0 +
      {r : ℝ | 0 < T ∧ f T = r}.indicator (fun _ => (1 : ℝ≥0∞)) 0 := by
  classical
  let z : Set ℝ := {t | t ∈ Icc 0 T ∧ f t = 0}
  change (z.encard : ℝ≥0∞) = _
  have ha0 : 0 ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have haT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  by_cases h0 : f 0 = 0
  · have hz : z = {0} := hu.eq_singleton_of_mem (show 0 ∈ z from ⟨ha0, h0⟩)
    have hnot : ¬ (0 < T ∧ f T = 0) := fun h => h.1.ne (hu (show 0 ∈ z from ⟨ha0,h0⟩) (show T ∈ z from ⟨haT,h.2⟩))
    simp [hz, h0, hnot]
  by_cases h1 : 0 < T ∧ f T = 0
  · have hz : z = {T} := hu.eq_singleton_of_mem (show T ∈ z from ⟨haT,h1.2⟩)
    simp [hz, h0, h1.1, h1.2]
  have hT0 : f T ≠ 0 := fun h => h1 ⟨lt_of_le_of_ne hT (fun e => h0 (e.symm ▸ h)), h⟩
  by_cases h2 : f T < 0 ∧ 0 < f 0
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hT hc ⟨h2.1.le,h2.2.le⟩
    have hz : z = {t} := hu.eq_singleton_of_mem (show t ∈ z from ⟨ht,hft⟩)
    simp [hz, h0, h2, hT0]
  · have hz : z = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hlow : f T ≤ 0 := (ha ht.1 haT ht.1.2).trans_eq ht.2
      have hhigh : 0 ≤ f 0 := ht.2.symm.trans_le (ha ha0 ht.1 ht.1.1)
      exact h2 ⟨lt_of_le_of_ne hlow hT0, lt_of_le_of_ne hhigh (Ne.symm h0)⟩
    simp [hz, h0, h2, hT0]

lemma count_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
    {U : ℝ → Ω → ℝ} (hT : 0 ≤ T) (hU : Measurable (Function.uncurry U))
    (hp : ∀ᵐ ω ∂P, AntitoneOn (fun t => U t ω) (Icc 0 T) ∧ ContinuousOn (fun t => U t ω) (Icc 0 T))
    (hu : ∀ᵐ ω ∂P, {t | t ∈ Icc 0 T ∧ U t ω = 0}.Subsingleton) :
    (∫⁻ ω, (↑({t | t ∈ Icc 0 T ∧ U t ω = 0} : Set ℝ).encard : ℝ≥0∞) ∂P) =
      P {ω | U T ω < 0 ∧ 0 < U 0 ω} + P {ω | U 0 ω = 0} + P {ω | 0 < T ∧ U T ω = 0} := by
  classical
  let A := {ω | U T ω < 0 ∧ 0 < U 0 ω}
  let B := {ω | U 0 ω = 0}
  let C := {ω | 0 < T ∧ U T ω = 0}
  have hm (t : ℝ) : Measurable (U t) := hU.comp (measurable_const.prodMk measurable_id)
  have hA : MeasurableSet A := (measurableSet_lt (hm T) measurable_const).inter (measurableSet_lt measurable_const (hm 0))
  have hB : MeasurableSet B := measurableSet_eq_fun (hm 0) measurable_const
  have hC : MeasurableSet C := (MeasurableSet.const _).inter (measurableSet_eq_fun (hm T) measurable_const)
  change _ = P A + P B + P C
  calc
    _ = ∫⁻ ω, A.indicator (fun _ => 1) ω + B.indicator (fun _ => 1) ω + C.indicator (fun _ => 1) ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hp, hu] with ω hw huω
      simpa only [A,B,C, indicator_apply, mem_ofPred_eq] using count hT hw.1 hw.2 huω
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const.indicator hC),
        lintegral_add_right _ (measurable_const.indicator hB)]
      simp only [lintegral_indicator_const hA, lintegral_indicator_const hB, lintegral_indicator_const hC, one_mul]

lemma tube {K : Set ℝ} (hK : IsCompact K) {G : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ≥0∞}
    (hG : IsOpen G) (hG0 : ∀ t ∈ K, (t, 0) ∈ G)
    (hq : ∀ t ∈ K, q (t, 0) < ⊤ ∧ ContinuousAt q (t, 0)) :
    ∃ W : Set ℝ, IsOpen W ∧ (0 : ℝ) ∈ W ∧ K ×ˢ W ⊆ G ∧
      ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ t ∈ K, ∀ r ∈ W, q (t, r) ≤ c := by
  obtain ⟨c, hc, hqc⟩ : ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ t ∈ K, q (t, 0) < c := by
    have hcont : ContinuousOn (fun t : ℝ => q (t, 0)) K := fun t ht =>
      ((hq t ht).2.comp (f := fun s : ℝ => (s, (0 : ℝ))) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    by_cases hne : K.Nonempty
    · obtain ⟨t, ht, hm⟩ := hK.exists_isMaxOn hne hcont
      obtain ⟨c, hlt, hc⟩ := exists_between (hq t ht).1
      exact ⟨c, hc, fun s hs => (hm hs).trans_lt hlt⟩
    · exact ⟨1, ENNReal.one_lt_top, fun t ht => (hne ⟨t, ht⟩).elim⟩
  let N := G ∩ interior {p | q p < c}
  have hN : IsOpen N := hG.inter isOpen_interior
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ N := by
    rintro ⟨t, r⟩ ⟨ht, hr⟩
    change r = 0 at hr
    subst r
    exact ⟨hG0 t ht, mem_interior_iff_mem_nhds.mpr ((hq t ht).2 (Iio_mem_nhds (hqc t ht)))⟩
  obtain ⟨A, W, hA, hW, hKA, h0, hAW⟩ := generalized_tube_lemma hK isCompact_singleton hN hsub
  refine ⟨W, hW, h0 (mem_singleton 0), fun p hp => (hAW ⟨hKA hp.1, hp.2⟩).1, c, hc, ?_⟩
  intro t ht r hr
  have hh : (t, r) ∈ {p | q p < c} := interior_subset (hAW (show (t,r) ∈ A ×ˢ W from ⟨hKA ht, hr⟩)).2
  exact le_of_lt hh

lemma level_cont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hn : ∀ᵐ ω ∂P, a ω ≠ 0 ∧ b ω ≠ 0) :
    ContinuousAt (fun r : ℝ => ∫⁻ ω, (Icc (b ω) (a ω)).indicator (fun _ => (1 : ℝ≥0∞)) r ∂P) 0 := by
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
  · apply Eventually.of_forall
    intro r
    exact measurable_const.indicator ((measurableSet_le hb measurable_const).inter (measurableSet_le measurable_const ha))
  · exact Eventually.of_forall (fun r => Eventually.of_forall (fun ω => indicator_le_self' (fun _ _ => zero_le) _))
  · simp
  · filter_upwards [hn] with ω hω
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hω.1 with hp | hp
    · filter_upwards [Ioi_mem_nhds hp] with r hr
      have hnr : r ∉ Icc (b ω) (a ω) := fun h => not_lt_of_ge h.2 hr
      have hn0 : (0 : ℝ) ∉ Icc (b ω) (a ω) := fun h => not_lt_of_ge h.2 hp
      simp [indicator_of_notMem hnr, indicator_of_notMem hn0]
    · rcases lt_or_gt_of_ne hω.2 with hm | hm
      · filter_upwards [Ioo_mem_nhds hm hp] with r hr
        have hnr : r ∈ Icc (b ω) (a ω) := ⟨hr.1.le, hr.2.le⟩
        have hn0 : (0 : ℝ) ∈ Icc (b ω) (a ω) := ⟨hm.le, hp.le⟩
        simp [indicator_of_mem hnr, indicator_of_mem hn0]
      · filter_upwards [Iio_mem_nhds hm] with r hr
        have hnr : r ∉ Icc (b ω) (a ω) := fun h => not_lt_of_ge h.1 hr
        have hn0 : (0 : ℝ) ∉ Icc (b ω) (a ω) := fun h => not_lt_of_ge h.1 hm
        simp [indicator_of_notMem hnr, indicator_of_notMem hn0]

lemma marginal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) {U : ℝ → Ω → ℝ} {v : ℝ → Ω → ℝ}
    (hU : Measurable (Function.uncurry U)) (hv : Measurable (Function.uncurry v))
    (hd : ∀ᵐ ω ∂P, AntitoneOn (fun t => U t ω) (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => U s ω) (-v t ω) (Icc a b) t)
    {G : Set (ℝ × ℝ)} {W : Set ℝ} {q : ℝ × ℝ → ℝ≥0∞}
    (hW : IsOpen W) (hGW : Icc a b ×ˢ W ⊆ G) (hq : Measurable q)
    (hden : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      let L := {r | (t, r) ∈ G}
      (Measure.map (U t) (P.withDensity (fun ω => ENNReal.ofReal (v t ω)))).restrict L =
        (volume.restrict L).withDensity (fun r => q (t, r))) :
    (fun r => ∫⁻ t in Icc a b, q (t, r)) =ᵐ[volume.restrict W]
      (fun r => ∫⁻ ω, (Icc (U b ω) (U a ω)).indicator (fun _ => (1 : ℝ≥0∞)) r ∂P) := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let J (r : ℝ) (ω : Ω) := (Icc (U b ω) (U a ω)).indicator (fun _ => (1 : ℝ≥0∞)) r
  have hJ : Measurable (Function.uncurry J) := by
    have h1 : Measurable (fun p : ℝ × Ω => U b p.2) := hU.comp (measurable_const.prodMk measurable_snd)
    have h2 : Measurable (fun p : ℝ × Ω => U a p.2) := hU.comp (measurable_const.prodMk measurable_snd)
    exact measurable_const.indicator ((measurableSet_le h1 measurable_fst).inter (measurableSet_le measurable_fst h2))
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
  · exact (hq.comp measurable_swap).lintegral_prod_right'
  · exact hJ.lintegral_prod_right'
  intro s hs _
  rw [Measure.restrict_restrict hs]
  let D := s ∩ W
  have hD : MeasurableSet D := hs.inter hW.measurableSet
  let B (t : ℝ) (ω : Ω) := ENNReal.ofReal (v t ω) * D.indicator (fun _ => (1 : ℝ≥0∞)) (U t ω)
  have hB : Measurable (Function.uncurry B) := hv.ennreal_ofReal.mul ((measurable_const.indicator hD).comp hU)
  have hDQ : ∀ᵐ t ∂μ, (∫⁻ r in D, q (t, r)) = ∫⁻ ω, B t ω ∂P := by
    filter_upwards [hden, ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with t ht htK
    have hsub : D ⊆ {r | (t, r) ∈ G} := fun r hr => hGW ⟨htK, hr.2⟩
    have h1 : Measurable (U t) := hU.comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable (fun ω => ENNReal.ofReal (v t ω)) :=
      (hv.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have he := congrArg (fun m : Measure ℝ => m D) ht
    simp only [Measure.restrict_apply hD, inter_eq_left.mpr hsub, withDensity_apply _ hD] at he
    rw [Measure.restrict_restrict hD, inter_eq_left.mpr hsub] at he
    have hm : Measurable (D.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hD
    have hmass : (∫⁻ r, D.indicator (fun _ => (1 : ℝ≥0∞)) r ∂Measure.map (U t) (P.withDensity (fun ω => ENNReal.ofReal (v t ω)))) =
        (Measure.map (U t) (P.withDensity (fun ω => ENNReal.ofReal (v t ω)))) D := by
      rw [lintegral_indicator_const hD, one_mul]
    rw [← he, ← hmass, lintegral_map hm h1]
    exact lintegral_withDensity_eq_lintegral_mul P h2 (hm.comp h1)
  change (∫⁻ r in D, ∫⁻ t, q (t, r) ∂μ) = ∫⁻ r in D, ∫⁻ ω, J r ω ∂P
  have hq' : Measurable (Function.uncurry (fun r t => q (t, r))) := hq.comp measurable_swap
  rw [lintegral_lintegral_swap hq'.aemeasurable,
    lintegral_lintegral_swap hJ.aemeasurable, lintegral_congr_ae hDQ,
    lintegral_lintegral_swap hB.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hd] with ω ⟨ha, hder⟩
  have himg : (fun t => U t ω) '' Icc a b = Icc (U b ω) (U a ω) := by
    apply Subset.antisymm _ (intermediate_value_Icc' hab (fun t ht => (hder t ht).continuousWithinAt))
    rintro r ⟨t, ht, rfl⟩
    exact ⟨ha ht ⟨hab, le_rfl⟩ ht.2, ha ⟨le_rfl, hab⟩ ht ht.1⟩
  have hcv := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Icc hder ha (D.indicator (fun _ => 1))
  rw [himg] at hcv
  simp only [neg_neg] at hcv
  change (∫⁻ t, ENNReal.ofReal (v t ω) * D.indicator (fun _ => 1) (U t ω) ∂μ) = _
  rw [← hcv, ← lintegral_indicator hD, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro r
  by_cases h1 : r ∈ D <;> by_cases h2 : r ∈ Icc (U b ω) (U a ω) <;> simp [J, h1, h2]

lemma pick {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict s), p t) : ∃ t ∈ s, p t := by
  have hn0 : (volume : Measure ℝ) s ≠ 0 := hs.measure_pos volume hn |>.ne'
  have : NeZero (volume.restrict s) := ⟨fun h => hn0 (by simpa using congrArg (fun m : Measure ℝ => m univ) h)⟩
  exact ((ae_restrict_mem hs.measurableSet).and h).exists

lemma limit_eq {W : Set ℝ} (hW : IsOpen W) (h0 : (0 : ℝ) ∈ W) {f g : ℝ → ℝ≥0∞}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (he : f =ᵐ[volume.restrict W] g) : f 0 = g 0 := by
  by_contra hn
  have ho' : IsOpen {p : ℝ≥0∞ × ℝ≥0∞ | p.1 ≠ p.2} := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hopen : {r | f r ≠ g r} ∈ 𝓝 (0 : ℝ) :=
    (hf.prodMk hg).eventually (ho'.mem_nhds (show (f 0, g 0) ∈ _ from hn))
  obtain ⟨O, hO, ho, h0o⟩ := mem_nhds_iff.mp (inter_mem hopen (hW.mem_nhds h0))
  obtain ⟨r, hr, heq⟩ := pick ho ⟨0,h0o⟩ (ae_restrict_of_ae_restrict_of_subset (fun r hr => (hO hr).2) he)
  exact (hO hr).1 heq

lemma local_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) {U : ℝ → Ω → ℝ} {v : ℝ → Ω → ℝ}
    (hU : Measurable (Function.uncurry U)) (hv : Measurable (Function.uncurry v))
    (hd : ∀ᵐ ω ∂P, AntitoneOn (fun t => U t ω) (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => U s ω) (-v t ω) (Icc a b) t)
    (hn : ∀ᵐ ω ∂P, U a ω ≠ 0 ∧ U b ω ≠ 0)
    {G : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ≥0∞}
    (hG : IsOpen G) (hG0 : ∀ t ∈ Icc a b, (t, 0) ∈ G) (hq : Measurable q)
    (hqc : ∀ t ∈ Icc a b, q (t, 0) < ⊤ ∧ ContinuousAt q (t, 0))
    (hden : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      let L := {r | (t, r) ∈ G}
      (Measure.map (U t) (P.withDensity (fun ω => ENNReal.ofReal (v t ω)))).restrict L =
        (volume.restrict L).withDensity (fun r => q (t, r))) :
    (∫⁻ t in Icc a b, q (t, 0)) = P {ω | U b ω < 0 ∧ 0 < U a ω} := by
  obtain ⟨W, hW, hW0, hGW, c, hc, hbound⟩ := tube isCompact_Icc hG hG0 hqc
  have he := marginal hab hU hv hd hW hGW hq hden
  have hmeas (t : ℝ) : Measurable (U t) := hU.comp (measurable_const.prodMk measurable_id)
  have hcont : ContinuousAt (fun r : ℝ => ∫⁻ t in Icc a b, q (t, r)) 0 := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => c)
    · exact Eventually.of_forall (fun r => hq.comp (measurable_id.prodMk measurable_const))
    · filter_upwards [hW.mem_nhds hW0] with r hr
      filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with t ht
      exact hbound t ht r hr
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top hc.ne (isCompact_Icc.measure_lt_top.ne)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with t ht
      exact (hqc t ht).2.comp (f := fun r : ℝ => (t,r)) (continuousAt_const.prodMk continuousAt_id)
  rw [limit_eq hW hW0 hcont (level_cont (hmeas a) (hmeas b) hn) he]
  let A := {ω | U b ω < 0 ∧ 0 < U a ω}
  have hA : MeasurableSet A := (measurableSet_lt (hmeas b) measurable_const).inter (measurableSet_lt measurable_const (hmeas a))
  change _ = P A
  have hmass : (∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) = P A := by rw [lintegral_indicator_const hA, one_mul]
  rw [← hmass]
  apply lintegral_congr_ae
  filter_upwards [hn] with ω hω
  have heq : (0 : ℝ) ∈ Icc (U b ω) (U a ω) ↔ ω ∈ A := by
    change (U b ω ≤ 0 ∧ 0 ≤ U a ω) ↔ (U b ω < 0 ∧ 0 < U a ω)
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 hω.2, lt_of_le_of_ne h.2 (Ne.symm hω.1)⟩, fun h => ⟨h.1.le,h.2.le⟩⟩
  simp only [indicator_apply, heq]

lemma intervals {T : ℝ} (hT : 0 < T) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), p t) :
    ∃ (a b : ℕ → ℝ), Antitone a ∧ Monotone b ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 T) ∧
      (∀ k, 0 < a k ∧ a k ≤ b k ∧ b k < T ∧ p (a k) ∧ p (b k)) := by
  let A := {t | t ∈ Ioo 0 (T/2) ∧ p t}
  let B := {t | t ∈ Ioo (T/2) T ∧ p t}
  have hleft (z : ℝ) (hz : 0 < z) : ∃ t ∈ A, t < z := by
    have hh : Ioo 0 (min z (T/2)) ⊆ Ioo 0 T := fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith [min_le_right z (T/2)])⟩
    obtain ⟨t, ht, hpt⟩ := pick isOpen_Ioo (nonempty_Ioo.mpr (lt_min hz (by linarith))) (ae_restrict_of_ae_restrict_of_subset hh hp)
    exact ⟨t, ⟨⟨ht.1, ht.2.trans_le (min_le_right ..)⟩, hpt⟩, ht.2.trans_le (min_le_left ..)⟩
  have hright (z : ℝ) (hz : z < T) : ∃ t ∈ B, z < t := by
    have hh : Ioo (max z (T/2)) T ⊆ Ioo 0 T := fun t ht => ⟨lt_of_le_of_lt (by linarith [le_max_right z (T/2)]) ht.1, ht.2⟩
    obtain ⟨t, ht, hpt⟩ := pick isOpen_Ioo (nonempty_Ioo.mpr (max_lt hz (by linarith))) (ae_restrict_of_ae_restrict_of_subset hh hp)
    exact ⟨t, ⟨⟨(le_max_right ..).trans_lt ht.1, ht.2⟩, hpt⟩, (le_max_left ..).trans_lt ht.1⟩
  have hA : IsGLB A 0 := ⟨fun t ht => ht.1.1.le, fun z hz => le_of_not_gt (fun hn => by
    obtain ⟨t, ht, hlt⟩ := hleft z hn
    exact hlt.not_ge (hz ht))⟩
  have hB : IsLUB B T := ⟨fun t ht => ht.1.2.le, fun z hz => le_of_not_gt (fun hn => by
    obtain ⟨t, ht, hlt⟩ := hright z hn
    exact hlt.not_ge (hz ht))⟩
  obtain ⟨a, ha, _, hat, haA⟩ := hA.exists_seq_antitone_tendsto (by obtain ⟨t, ht, _⟩ := hleft T hT; exact ⟨t, ht⟩)
  obtain ⟨b, hb, _, hbt, hbB⟩ := hB.exists_seq_monotone_tendsto (by obtain ⟨t, ht, _⟩ := hright 0 hT; exact ⟨t, ht⟩)
  exact ⟨a,b,ha,hb,hat,hbt,fun k => ⟨(haA k).1.1, ((haA k).1.2.trans (hbB k).1.1).le, (hbB k).1.2, (haA k).2, (hbB k).2⟩⟩

lemma exhaustion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} {U : ℝ → Ω → ℝ} (hU : Measurable (Function.uncurry U))
    (hp : ∀ᵐ ω ∂P, AntitoneOn (fun t => U t ω) (Icc 0 T) ∧ ContinuousOn (fun t => U t ω) (Icc 0 T))
    {q : ℝ → ℝ≥0∞} (hq : Measurable q) {a b : ℕ → ℝ}
    (ha : Antitone a) (hb : Monotone b) (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop (𝓝 T))
    (hab : ∀ k, 0 < a k ∧ a k ≤ b k ∧ b k < T)
    (he : ∀ k, (∫⁻ t in Icc (a k) (b k), q t) = P {ω | U (b k) ω < 0 ∧ 0 < U (a k) ω}) :
    (∫⁻ t in Ioo 0 T, q t) = P {ω | U T ω < 0 ∧ 0 < U 0 ω} := by
  classical
  let K (k : ℕ) := Icc (a k) (b k)
  have hKs : ∀ k, K k ⊆ Ioo 0 T := fun k t ht => ⟨(hab k).1.trans_le ht.1, ht.2.trans_lt (hab k).2.2⟩
  have hUnion : (⋃ k, K k) = Ioo 0 T := by
    apply Subset.antisymm (iUnion_subset hKs)
    intro t ht
    obtain ⟨k, hk⟩ := ((hat.eventually (Iio_mem_nhds ht.1)).and (hbt.eventually (Ioi_mem_nhds ht.2))).exists
    exact mem_iUnion.mpr ⟨k, hk.1.le, hk.2.le⟩
  let C (a b : ℝ) := {ω | U b ω < 0 ∧ 0 < U a ω}
  have hmeas (t : ℝ) : Measurable (U t) := hU.comp (measurable_const.prodMk measurable_id)
  have hC (a b : ℝ) : MeasurableSet (C a b) :=
    (measurableSet_lt (hmeas b) measurable_const).inter (measurableSet_lt measurable_const (hmeas a))
  have haK (k : ℕ) : a k ∈ Icc 0 T := Ioo_subset_Icc_self (hKs k ⟨le_rfl, (hab k).2.1⟩)
  have hbK (k : ℕ) : b k ∈ Icc 0 T := Ioo_subset_Icc_self (hKs k ⟨(hab k).2.1, le_rfl⟩)
  have hT : 0 ≤ T := (haK 0).1.trans (haK 0).2
  have hlim : Tendsto (fun k => P (C (a k) (b k))) atTop (𝓝 (P (C 0 T))) := by
    simp_rw [← lintegral_indicator_one (hC _ _)]
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    · exact fun k => measurable_const.indicator (hC _ _)
    · intro k
      exact Eventually.of_forall (fun ω => indicator_le_self' (fun _ _ => zero_le) _)
    · simp
    · filter_upwards [hp] with ω ⟨hm, hc⟩
      apply tendsto_const_nhds.congr'
      by_cases h : ω ∈ C 0 T
      · have hal : Tendsto (fun k => U (a k) ω) atTop (𝓝 (U 0 ω)) :=
          (hc _ ⟨le_rfl, hT⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hat, Eventually.of_forall haK⟩)
        have hbl : Tendsto (fun k => U (b k) ω) atTop (𝓝 (U T ω)) :=
          (hc _ ⟨hT, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hbt, Eventually.of_forall hbK⟩)
        filter_upwards [hal.eventually (Ioi_mem_nhds h.2), hbl.eventually (Iio_mem_nhds h.1)] with k hk hk'
        have hh : ω ∈ C (a k) (b k) := ⟨hk',hk⟩
        simp [indicator_of_mem h, indicator_of_mem hh]
      · apply Eventually.of_forall
        intro k
        have hh : ω ∉ C (a k) (b k) := fun hk =>
          h ⟨(hm (hbK k) ⟨hT,le_rfl⟩ (hbK k).2).trans_lt hk.1,
            hk.2.trans_le (hm ⟨le_rfl,hT⟩ (haK k) (haK k).1)⟩
        simp [indicator_of_notMem h, indicator_of_notMem hh]
  have hmono : Monotone K := fun i j hij _ ht => ⟨(ha hij).trans ht.1, ht.2.trans (hb hij)⟩
  have hlin : Tendsto (fun k => ∫⁻ t in K k, q t) atTop (𝓝 (∫⁻ t in Ioo 0 T, q t)) := by
    have hsup : (∫⁻ t in Ioo 0 T, q t) = ⨆ k, ∫⁻ t in K k, q t := by
      rw [← lintegral_indicator measurableSet_Ioo]
      have heq (t : ℝ) : (Ioo 0 T).indicator q t = ⨆ k, (K k).indicator q t := by
        by_cases ht : t ∈ Ioo 0 T
        · obtain ⟨k, hk⟩ := mem_iUnion.mp (hUnion.symm ▸ ht)
          rw [indicator_of_mem ht]
          exact le_antisymm ((indicator_of_mem hk q).symm.trans_le (le_iSup (fun j => (K j).indicator q t) k))
            (iSup_le (fun j => indicator_le_self' (fun _ _ => zero_le) _))
        · have hnot (k : ℕ) : t ∉ K k := fun h => ht (hKs k h)
          simp [indicator_of_notMem ht, indicator_of_notMem (hnot _)]
      simp_rw [heq]
      rw [lintegral_iSup (fun k => hq.indicator (show MeasurableSet (K k) from measurableSet_Icc))
        (fun i j hij t => by
          by_cases hi : t ∈ K i
          · rw [indicator_of_mem hi, indicator_of_mem (hmono hij hi)]
          · rw [indicator_of_notMem hi]; exact zero_le)]
      congr 1
      funext k
      exact lintegral_indicator (show MeasurableSet (K k) from measurableSet_Icc) q
    rw [hsup]
    exact tendsto_atTop_iSup (fun i j hij => lintegral_mono_set (hmono hij))
  exact tendsto_nhds_unique (hlin.congr (fun k => he k)) hlim

lemma rice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 ≤ T) {U v : ℝ → Ω → ℝ}
    (hU : Measurable (Function.uncurry U)) (hv : Measurable (Function.uncurry v))
    (hp : ∀ᵐ ω ∂P, AntitoneOn (fun t => U t ω) (Icc 0 T) ∧ ContinuousOn (fun t => U t ω) (Icc 0 T))
    (hd : ∀ᵐ ω ∂P, ∀ t ∈ Ioo 0 T, HasDerivAt (fun z => U z ω) (-v t ω) t)
    (hfin : P {ω | {t | t ∈ Icc 0 T ∧ U t ω = 0}.Infinite} = 0)
    {G : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ≥0∞}
    (hG : IsOpen G) (hG0 : ∀ t ∈ Ioo 0 T, (t, 0) ∈ G) (hq : Measurable q)
    (hden : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      let L := {r | (t, r) ∈ G}
      (Measure.map (U t) (P.withDensity (fun ω => ENNReal.ofReal (v t ω)))).restrict L =
        (volume.restrict L).withDensity (fun r => q (t, r)))
    (hqc : ∀ t ∈ Ioo 0 T, q (t, 0) < ⊤ ∧ ContinuousAt q (t, 0)) :
    (∫⁻ ω, (↑({t | t ∈ Icc 0 T ∧ U t ω = 0} : Set ℝ).encard : ℝ≥0∞) ∂P) =
      (∫⁻ t in Ioo 0 T, q (t, 0)) + P {ω | U 0 ω = 0} + P {ω | 0 < T ∧ U T ω = 0} := by
  have hfa : ∀ᵐ ω ∂P, ¬ {t | t ∈ Icc 0 T ∧ U t ω = 0}.Infinite := ae_iff.mpr (by simpa only [not_not] using hfin)
  have hu : ∀ᵐ ω ∂P, {t | t ∈ Icc 0 T ∧ U t ω = 0}.Subsingleton := by
    filter_upwards [hp, hfa] with ω hw hf
    exact unique_zero hw.1 (not_infinite.mp hf)
  rw [count_mean hT hU hp hu]
  suffices he : (∫⁻ t in Ioo 0 T, q (t, 0)) = P {ω | U T ω < 0 ∧ 0 < U 0 ω} by rw [he]
  rcases hT.eq_or_lt with h0 | hpos
  · subst T
    simp only [Ioo_self, Measure.restrict_empty, lintegral_zero_measure]
    have he : {ω | U 0 ω < 0 ∧ 0 < U 0 ω} = ∅ := eq_empty_iff_forall_notMem.mpr (fun ω h => h.1.not_ge h.2.le)
    rw [he, measure_empty]
  obtain ⟨a,b,ha,hb,hat,hbt,hab⟩ := intervals hpos (atom_free hU hu)
  apply exhaustion hU hp (hq.comp (measurable_id.prodMk measurable_const)) ha hb hat hbt
    (fun k => ⟨(hab k).1, (hab k).2.1, (hab k).2.2.1⟩)
  intro k
  have hs : Icc (a k) (b k) ⊆ Ioo 0 T := fun t ht => ⟨(hab k).1.trans_le ht.1, ht.2.trans_lt (hab k).2.2.1⟩
  apply local_eq (hab k).2.1 hU hv _ ((hab k).2.2.2.1.and (hab k).2.2.2.2) hG
    (fun t ht => hG0 t (hs ht)) hq (fun t ht => hqc t (hs ht)) (ae_restrict_of_ae_restrict_of_subset hs hden)
  filter_upwards [hp,hd] with ω hw hw'
  exact ⟨hw.1.mono (fun t ht => Ioo_subset_Icc_self (hs ht)), fun t ht => (hw' t (hs ht)).hasDerivWithinAt⟩

end OMA.Rice

open OMA.Rice

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_372292.main := by
  intro Ω m P hP n g x₀ T x hT hg hcenter hx hpath
  dsimp only
  classical
  let U₀ (t : ℝ) (ω : Ω) := g (x t ω) ω
  let v₀ (t : ℝ) (ω : Ω) := ‖gradient (fun z => g z ω) (x t ω)‖ ^ 2
  have hde : ∀ᵐ ω ∂P, (Continuous (fun z => g z ω)) ∧ x 0 ω = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun z => U₀ z ω) (-v₀ t ω) (Icc 0 T) t := by
    filter_upwards [hpath] with ω ⟨hc,hx0,hh⟩
    exact ⟨hc.continuous,hx0,energy hc hh⟩
  obtain ⟨s,hs,hsa,hgood,hgm⟩ := joint hg.aemeasurable hde
  obtain ⟨y, hym, hy⟩ := extend_joint hT hx
  let U (t : ℝ) (ω : Ω) := s.indicator (g (y t ω)) ω
  have hU : Measurable (Function.uncurry U) := hgm.comp (hym.prodMk measurable_snd)
  have hcopy (ω : Ω) (hw : ω ∈ s) (t : ℝ) (ht : t ∈ Icc 0 T) : U t ω = U₀ t ω := by
    simp only [U,U₀,indicator_of_mem hw,hy t ht]
  let w (t : ℝ) (ω : Ω) := s.indicator (v₀ t) ω
  let v (t : ℝ) (ω : Ω) := (Ioo 0 T).indicator (fun z => w z ω) t
  have hd (ω : Ω) (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun z => U z ω) (-w t ω) t := by
    by_cases hw : ω ∈ s
    · have hm := Ioo_subset_Icc_self ht
      have h := ((hgood ω hw).2 t hm).congr (fun z hz => hcopy ω hw z hz) (hcopy ω hw t hm)
      simpa only [w,indicator_of_mem hw] using h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · simpa only [U,w,indicator_of_notMem hw,neg_zero] using (hasDerivAt_const t (0 : ℝ))
  have hv : Measurable (Function.uncurry v) := speed hU hd
  have hp : ∀ᵐ ω ∂P, AntitoneOn (fun t => U t ω) (Icc 0 T) ∧ ContinuousOn (fun t => U t ω) (Icc 0 T) := by
    filter_upwards [hsa] with ω hw
    have hh (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun z => U z ω) (-v₀ t ω) (Icc 0 T) t :=
      ((hgood ω hw).2 t ht).congr (fun z hz => hcopy ω hw z hz) (hcopy ω hw t ht)
    exact ⟨anti (fun t => sq_nonneg _) hh, fun t ht => (hh t ht).continuousWithinAt⟩
  let Z₀ (ω : Ω) := {t | t ∈ Icc 0 T ∧ U₀ t ω = 0}
  let Z (ω : Ω) := {t | t ∈ Icc 0 T ∧ U t ω = 0}
  have hz : Z₀ =ᵐ[P] Z := by
    filter_upwards [hsa] with ω hw
    ext t
    change (t ∈ Icc 0 T ∧ U₀ t ω = 0) ↔ (t ∈ Icc 0 T ∧ U t ω = 0)
    by_cases ht : t ∈ Icc 0 T
    · rw [hcopy ω hw t ht]
    · simp [ht]
  have hcnt : (∫⁻ ω, (↑(Z₀ ω).encard : ℝ≥0∞) ∂P) = ∫⁻ ω, (↑(Z ω).encard : ℝ≥0∞) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hz] with ω hw
    rw [hw]
  have hinf : P {ω | (Z₀ ω).Infinite} = P {ω | (Z ω).Infinite} := by
    apply measure_congr
    filter_upwards [hz] with ω hw
    change (Z₀ ω).Infinite = (Z ω).Infinite
    rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · change (0 < P {ω | (Z₀ ω).Infinite}) → (∫⁻ ω, (↑(Z₀ ω).encard : ℝ≥0∞) ∂P) = ⊤
    rw [hinf,hcnt]
    exact infinite_count hU (hp.mono (fun _ h => h.1))
  · intro hi G q hG hG0 hq hden hqc
    have hvm (t : ℝ) (ht : t ∈ Ioo 0 T) : (fun ω => ENNReal.ofReal (v₀ t ω)) =ᵐ[P] (fun ω => ENNReal.ofReal (v t ω)) := by
      filter_upwards [hsa] with ω hw
      simp only [v,w,indicator_of_mem ht,indicator_of_mem hw]
    have hUm (t : ℝ) (ht : t ∈ Icc 0 T) : U₀ t =ᵐ[P] U t := hsa.mono (fun ω hw => (hcopy ω hw t ht).symm)
    have hden' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        let L := {r | (t,r) ∈ G}
        (Measure.map (U t) (P.withDensity (fun ω => ENNReal.ofReal (v t ω)))).restrict L =
          (volume.restrict L).withDensity (fun r => q (t,r)) := by
      filter_upwards [hden, ae_restrict_mem (μ := volume) (s := Ioo 0 T) measurableSet_Ioo] with t hdens ht
      have hD := withDensity_congr_ae (hvm t ht)
      let ν := P.withDensity (fun ω => ENNReal.ofReal (v t ω))
      have hm : Measure.map (U₀ t) ν = Measure.map (U t) ν :=
        Measure.map_congr ((withDensity_absolutelyContinuous P (fun ω => ENNReal.ofReal (v t ω))).ae_le
          (hUm t (Ioo_subset_Icc_self ht)))
      change (Measure.map (U₀ t) (P.withDensity (fun ω => ENNReal.ofReal (v₀ t ω)))).restrict _ = _ at hdens
      rw [hD, hm] at hdens
      exact hdens
    have h0 : P {ω | U₀ 0 ω = 0} = P {ω | U 0 ω = 0} := by
      apply measure_congr
      filter_upwards [hUm 0 ⟨le_rfl,hT⟩] with ω hw
      change (U₀ 0 ω = 0) = (U 0 ω = 0)
      rw [hw]
    have h1 : P {ω | 0 < T ∧ U₀ T ω = 0} = P {ω | 0 < T ∧ U T ω = 0} := by
      apply measure_congr
      filter_upwards [hUm T ⟨hT,le_rfl⟩] with ω hw
      change (0 < T ∧ U₀ T ω = 0) = (0 < T ∧ U T ω = 0)
      rw [hw]
    change (∫⁻ ω, (↑(Z₀ ω).encard : ℝ≥0∞) ∂P) = _ + P {ω | U₀ 0 ω = 0} + P {ω | 0 < T ∧ U₀ T ω = 0}
    rw [hcnt,h0,h1]
    exact rice hT hU hv hp (Eventually.of_forall (fun ω t ht => by simpa only [v,indicator_of_mem ht] using hd ω t ht))
      (hinf.symm.trans hi) hG hG0 hq hden' hqc
  · intro u hu
    refine tail (hg.hasGaussianLaw_eval x₀) (hcenter x₀) ?_ hu
    filter_upwards [hde] with ω ⟨_,hx0,hw⟩
    have ha := anti (fun t => sq_nonneg ‖gradient (fun y => g y ω) (x t ω)‖) hw
    change sSup ((fun t => U₀ t ω) '' Icc 0 T) = g x₀ ω
    have he : U₀ 0 ω = g x₀ ω := congrArg (fun z => g z ω) hx0
    rw [← he]
    apply IsGreatest.csSup_eq
    refine ⟨⟨0, ⟨le_rfl,hT⟩, rfl⟩, ?_⟩
    intro r hr
    obtain ⟨t,ht,hr'⟩ := hr
    rw [← hr']
    exact ha ⟨le_rfl,hT⟩ ht ht.1
