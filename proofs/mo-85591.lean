import OMAStatements.S_mo_85591

open MeasureTheory Set Filter Topology
namespace OMA.S_mo_85591

section
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

lemma ind_dom {s : Set X} (hs : NullMeasurableSet s μ) :
    Admissible μ (s.indicator (1 : X → ℂ)) := by
  refine ⟨(aemeasurable_const (b := (1 : ℂ))).indicator₀ hs, 1, ?_⟩
  intro x
  by_cases h : x ∈ s <;> simp [h]

variable [TopologicalSpace X] {ρ : (X → ℂ) → X → ℂ}

/-- A character seeing an indicator can take only values in the closure
of the range of the function on that set. -/
lemma in_closure (hρ : StrongLifting μ ρ) {f : X → ℂ} (hf : Admissible μ f)
    {s : Set X} (hs : NullMeasurableSet s μ) (x : X)
    (hx : ρ (s.indicator 1) x ≠ 0) : ρ f x ∈ closure (f '' s) := by
  let z := ρ f x
  by_contra hout
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds hout)
  have sep (y : X) (hy : y ∈ s) : r ≤ ‖f y + -z‖ := by
    rw [← sub_eq_add_neg, ← dist_eq_norm]
    exact le_of_not_gt fun h => hball h (subset_closure (mem_image_of_mem f hy))
  let g : X → ℂ := fun _ => -z
  have hg : Admissible μ g := ⟨aemeasurable_const, ‖-z‖, fun _ => le_rfl⟩
  have hp : Admissible μ (f + g) := by
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨hf.1.add hg.1, C + ‖-z‖, fun y =>
      (norm_add_le (f y) (g y)).trans (add_le_add (hC y) le_rfl)⟩
  let q := s.indicator (f + g)⁻¹
  have hq : Admissible μ q := by
    refine ⟨hp.1.inv.indicator₀ hs, r⁻¹, fun y => ?_⟩
    by_cases hy : y ∈ s
    · rw [show q y = ((f + g) y)⁻¹ from indicator_of_mem hy _, norm_inv]
      exact (inv_le_inv₀ (hr.trans_le (sep y hy)) hr).mpr (sep y hy)
    · simp [q, hy, hr.le]
  have he : (f + g) * q = s.indicator 1 := by
    funext y
    by_cases hy : y ∈ s
    · have hne : (f + g) y ≠ 0 := norm_pos_iff.mp (hr.trans_le (sep y hy))
      rw [Pi.mul_apply, show q y = ((f + g) y)⁻¹ from indicator_of_mem hy _,
        mul_inv_cancel₀ hne, indicator_of_mem hy, Pi.one_apply]
    · simp [q, hy]
  apply hx
  rw [← he, hρ.mul _ _ hp hq, hρ.add _ _ hf hg, hρ.fixes g hg continuous_const]
  simp [g, z]

theorem indicator_test [IsFiniteMeasure ν] (hρ : StrongLifting μ ρ) :
    (∀ f, Admissible μ f → Integrable (ρ f) ν) ↔
    ∀ s : Set X, NullMeasurableSet s μ →
      NullMeasurableSet {x | ρ (s.indicator 1) x ≠ 0} ν := by
  constructor
  · intro h s hs
    exact (h _ (ind_dom hs)).aemeasurable.nullMeasurable
      (measurableSet_singleton (0 : ℂ)).compl
  intro h f hf
  obtain ⟨C, hC⟩ := (hρ.maps f hf).2
  refine Integrable.of_bound ?_ C (ae_of_all _ hC)
  suffices hh : NullMeasurable (ρ f) ν from hh.aemeasurable.aestronglyMeasurable
  change @Measurable (NullMeasurableSpace X ν) ℂ _ _ (ρ f)
  apply measurable_of_isOpen
  intro V hV
  change NullMeasurableSet (ρ f ⁻¹' V) ν
  let B := {U ∈ TopologicalSpace.countableBasis ℂ | closure U ⊆ V}
  have base := TopologicalSpace.isBasis_countableBasis ℂ
  have good (U : Set ℂ) (hU : U ∈ B) : NullMeasurableSet (f ⁻¹' U) μ :=
    hf.1.nullMeasurable (base.isOpen hU.1).measurableSet
  let A := fun U : Set ℂ => {x | ρ ((f ⁻¹' U).indicator 1) x ≠ 0}
  suffices eq : ρ f ⁻¹' V = ⋃ U ∈ B, A U by
    rw [eq]
    exact NullMeasurableSet.biUnion
      ((TopologicalSpace.countable_countableBasis ℂ).mono fun _ ha => ha.1)
      (fun U hU => h _ (good U hU))
  ext x
  simp only [mem_preimage, mem_iUnion, exists_prop]
  constructor
  · intro hx
    obtain ⟨W, hw, hc, hwv⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hx)
    obtain ⟨U, hu, hxu, huw⟩ := base.mem_nhds_iff.mp hw
    have hU : U ∈ B := ⟨hu, (closure_minimal huw hc).trans hwv⟩
    refine ⟨U, hU, ?_⟩
    let s := f ⁻¹' U
    have hs : NullMeasurableSet s μ := good U hU
    have hz : ρ (sᶜ.indicator 1) x = 0 := by
      by_contra hn
      have hm := in_closure hρ hf hs.compl x hn
      exact closure_minimal (show f '' sᶜ ⊆ Uᶜ by
        rintro _ ⟨y, hy, rfl⟩; exact hy) (base.isOpen hu).isClosed_compl hm hxu
    have hi : s.indicator (1 : X → ℂ) + sᶜ.indicator 1 = 1 := by
      funext y
      by_cases hy : y ∈ s <;> simp [hy]
    have he := congrFun (hρ.add _ _ (ind_dom hs) (ind_dom hs.compl)) x
    rw [hi, hρ.one, Pi.add_apply, hz, add_zero, Pi.one_apply] at he
    exact fun hzero => one_ne_zero (he.trans hzero)
  · rintro ⟨U, hu, hx⟩
    exact hu.2 (closure_mono (image_preimage_subset f U) (in_closure hρ hf (good U hu) x hx))
end

/-- Each point gets an ultrafilter converging to it and carried by the atoms.
At an atom the filter must be principal. Elsewhere the choice between the two
dense sets prescribes one bit independently. -/
lemma select_filters (D E S : Set ℝ) (hd : Dense D) (he : Dense E) (dis : Disjoint D E) :
    ∃ U : ℝ → Ultrafilter ℝ, ∀ x,
      (U x : Filter ℝ) ≤ 𝓝 x ∧
      (D ∪ E ∈ (U x : Filter ℝ)) ∧
      (x ∈ D ∪ E → (U x : Filter ℝ) = pure x) ∧
      (x ∉ D ∪ E → ∀ᶠ y in (U x : Filter ℝ), (y ∈ E ↔ x ∈ S)) := by
  classical
  apply Classical.axiomOfChoice (r := fun (x : ℝ) (u : Ultrafilter ℝ) =>
      (u : Filter ℝ) ≤ 𝓝 x ∧
      (D ∪ E ∈ (u : Filter ℝ)) ∧
      (x ∈ D ∪ E → (u : Filter ℝ) = pure x) ∧
      (x ∉ D ∪ E → ∀ᶠ y in (u : Filter ℝ), (y ∈ E ↔ x ∈ S)))
  intro x
  by_cases h : x ∈ D ∪ E
  · refine ⟨pure x, ?_⟩
    rw [Ultrafilter.coe_pure]
    exact ⟨pure_le_nhds _, h, fun _ => rfl, fun hn => False.elim (hn h)⟩
  by_cases hx : x ∈ S
  · have := mem_closure_iff_nhdsWithin_neBot.mp (he x)
    have le := Ultrafilter.of_le (𝓝[E] x)
    have m : E ∈ (Ultrafilter.of (𝓝[E] x) : Filter ℝ) := le self_mem_nhdsWithin
    refine ⟨Ultrafilter.of (𝓝[E] x), le.trans nhdsWithin_le_nhds,
      mem_of_superset m subset_union_right, fun hh => False.elim (h hh), fun _ => ?_⟩
    exact mem_of_superset m (fun _ hy => iff_of_true hy hx)
  · have := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
    have le := Ultrafilter.of_le (𝓝[D] x)
    have m : D ∈ (Ultrafilter.of (𝓝[D] x) : Filter ℝ) := le self_mem_nhdsWithin
    refine ⟨Ultrafilter.of (𝓝[D] x), le.trans nhdsWithin_le_nhds,
      mem_of_superset m subset_union_left, fun hh => False.elim (h hh), fun _ => ?_⟩
    exact mem_of_superset m (fun _ hy => iff_of_false (disjoint_left.mp dis hy) hx)

noncomputable def liftAlong (U : ℝ → Ultrafilter ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  (U x : Filter ℝ).limUnder f

lemma lift_limit {μ : Measure ℝ} (U : ℝ → Ultrafilter ℝ) {f : ℝ → ℂ}
    (hf : Admissible μ f) (x : ℝ) :
    Tendsto f (U x : Filter ℝ) (𝓝 (liftAlong U f x)) := by
  obtain ⟨C, hC⟩ := hf.2
  have le : (Ultrafilter.map f (U x) : Filter ℂ) ≤ 𝓟 (Metric.closedBall (0 : ℂ) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' (fun y => by simpa using hC y)
  obtain ⟨a, -, h⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ le
  rw [Ultrafilter.coe_map] at h
  have ht : Tendsto f (U x : Filter ℝ) (𝓝 a) := h
  rwa [liftAlong, ht.limUnder_eq]

lemma strong {μ : Measure ℝ} {B : Set ℝ} (hB : ∀ᵐ x ∂μ, x ∈ B)
    (ha : ∀ x ∈ B, μ {x} ≠ 0) (U : ℝ → Ultrafilter ℝ)
    (hl : ∀ x, (U x : Filter ℝ) ≤ 𝓝 x)
    (hm : ∀ x, B ∈ (U x : Filter ℝ))
    (hp : ∀ x ∈ B, (U x : Filter ℝ) = pure x) : StrongLifting μ (liftAlong U) := by
  have rep (f : ℝ → ℂ) : liftAlong U f =ᵐ[μ] f := by
    filter_upwards [hB] with x hx
    rw [liftAlong, hp x hx]
    exact (tendsto_pure_nhds f x).limUnder_eq
  constructor
  · intro f hf
    obtain ⟨C, hC⟩ := hf.2
    refine ⟨hf.1.congr (rep f).symm, C, fun x => ?_⟩
    exact isClosed_le continuous_norm continuous_const |>.mem_of_tendsto
      (lift_limit U hf x) (Eventually.of_forall hC)
  · funext x
    exact (tendsto_const_nhds (x := (1 : ℂ)) (f := (U x : Filter ℝ))).limUnder_eq
  · intro f g hf hg
    funext x
    exact ((lift_limit U hf x).add (lift_limit U hg x)).limUnder_eq
  · intro c f hf
    funext x
    exact ((lift_limit U hf x).const_smul c).limUnder_eq
  · intro f g hf hg
    funext x
    exact ((lift_limit U hf x).mul (lift_limit U hg x)).limUnder_eq
  · exact fun f _ => rep f
  · intro f g hf hg hfg
    have eq (y : ℝ) (hy : y ∈ B) : f y = g y := by
      by_contra h
      exact ha y hy (measure_mono_null (singleton_subset_iff.mpr h) (ae_iff.mp hfg))
    funext x
    exact ((lift_limit U hg x).congr' (mem_of_superset (hm x)
      (fun y hy => (eq y hy).symm))).limUnder_eq
  · intro f _ hc
    funext x
    exact (hc.continuousAt.tendsto.mono_left (hl x)).limUnder_eq

section
open scoped Pointwise


theorem exists_bad_set :
    ∃ S : Set ℝ, ¬ NullMeasurableSet S (volume.restrict (Icc (0 : ℝ) 1)) := by
  classical
  let I := Icc (0 : ℝ) 1
  let R : Setoid I :=
    { r := fun x y => ∃ q : ℚ, (x : ℝ) - (y : ℝ) = (q : ℝ)
      iseqv := by
        constructor
        · intro x
          exact ⟨0, by simp⟩
        · rintro x y ⟨q, hq⟩
          exact ⟨-q, by push_cast; linarith⟩
        · rintro x y z ⟨q, hq⟩ ⟨r, hr⟩
          exact ⟨q + r, by push_cast; linarith⟩ }
  let T : Set ℝ := range (fun c : Quotient R => (c.out : ℝ))
  have hTI : T ⊆ I := by
    rintro _ ⟨c, rfl⟩
    exact c.out.property
  refine ⟨T, fun hT => ?_⟩
  have hmeasure : NullMeasurableSet T (volume : Measure ℝ) :=
    (nullMeasurableSet_restrict_of_subset hTI).mp hT
  have hpos : 0 < volume T := by
    by_contra! hzero
    have hzero' : volume T = 0 := nonpos_iff_eq_zero.mp hzero
    let U (q : ℚ) : Set ℝ := (fun x : ℝ => x + (- (q : ℝ))) ⁻¹' T
    have hU (q : ℚ) : volume (U q) = 0 := by
      change volume ((fun x : ℝ => x + (- (q : ℝ))) ⁻¹' T) = 0
      rw [measure_preimage_add_right, hzero']
    have hcover : I ⊆ ⋃ q : ℚ, U q := by
      intro x hx
      let c : Quotient R := Quotient.mk R ⟨x, hx⟩
      have hc : R.r ⟨x, hx⟩ c.out := Quotient.exact (Quotient.out_eq c).symm
      obtain ⟨q, hq⟩ := hc
      refine mem_iUnion.mpr ⟨q, ?_⟩
      refine ⟨c, ?_⟩
      change (c.out : ℝ) = x + (- (q : ℝ))
      change x - (c.out : ℝ) = (q : ℝ) at hq
      linarith
    have hz : volume I = 0 := measure_mono_null hcover (measure_iUnion_null hU)
    simp [I, Real.volume_Icc] at hz
  obtain ⟨E, hET, hE, hEq⟩ := hmeasure.exists_measurable_subset_ae_eq
  have hposE : 0 < volume E := by rwa [measure_congr hEq]
  have hnhds : E - E ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume E hE hposE
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
  have hqball : (q : ℝ) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]
    exact hqδ
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp (hball hqball)
  obtain ⟨c, rfl⟩ := hET ha
  obtain ⟨d, rfl⟩ := hET hb
  have hcd : c = d :=
    (Quotient.out_equiv_out (s := R)).mp (show R.r c.out d.out from ⟨q, hab⟩)
  subst d
  linarith

end

section
open scoped ENNReal


theorem dense_atoms : ∃ (μ : Measure ℝ) (D E : Set ℝ),
    IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ D.Countable ∧ E.Countable ∧ Dense D ∧ Dense E ∧
    Disjoint D E ∧ (∀ᵐ x ∂μ, x ∈ D ∪ E) ∧ (∀ x ∈ D ∪ E, μ {x} ≠ 0) := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨E, hED, hEc, hEd⟩ := (hDc.dense_compl ℝ).exists_countable_dense_subset
  have hdis : Disjoint D E := disjoint_compl_right.mono_right hED
  let : Countable (D ∪ E : Set ℝ) := (hDc.union hEc).to_subtype
  let : Encodable (D ∪ E : Set ℝ) := Encodable.ofCountable _
  let w (i : (D ∪ E : Set ℝ)) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ Encodable.encode i
  let ν (i : (D ∪ E : Set ℝ)) : Measure ℝ := w i • Measure.dirac (i : ℝ)
  let μ : Measure ℝ := Measure.sum ν
  have hfinite : IsFiniteMeasure μ := by
    constructor
    change Measure.sum ν univ < ∞
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa only [ν, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one] using
      (ENNReal.tsum_geometric_two_encode_le_two (ι := ↑(D ∪ E)).trans_lt
        (ENNReal.ofNat_lt_top (n := 2)))
  have hatom (x : ℝ) (hx : x ∈ D ∪ E) : μ {x} ≠ 0 := by
    let i : (D ∪ E : Set ℝ) := ⟨x,hx⟩
    have hle : ν i {x} ≤ μ {x} := Measure.le_sum ν i {x}
    have hw : 0 < w i := pos_iff_ne_zero.mpr (by simp [w])
    have hν : ν i {x} = w i := by
      simp [ν, i, Measure.smul_apply]
    exact (hw.trans_le (hν ▸ hle)).ne'
  have hopen : μ.IsOpenPosMeasure := by
    constructor
    intro U hU hUn
    obtain ⟨x, hxU, hxD⟩ := hDd.inter_open_nonempty U hU hUn
    exact (pos_iff_ne_zero.mpr (hatom x (Or.inl hxD))).trans_le
      (measure_mono (singleton_subset_iff.mpr hxU)) |>.ne'
  have hae : ∀ᵐ x ∂μ, x ∈ D ∪ E := by
    rw [ae_iff]
    change Measure.sum ν (D ∪ E)ᶜ = 0
    apply Measure.sum_apply_eq_zero.mpr
    intro i
    have hi : (i : ℝ) ∉ (D ∪ E)ᶜ := fun h => h i.property
    simp only [ν, Measure.smul_apply, Measure.dirac_apply, indicator_of_notMem hi, smul_zero]
  exact ⟨μ, D, E, hfinite, hopen, hDc, hEc, hDd, hEd, hdis, hae, hatom⟩

end

end OMA.S_mo_85591

open OMA.S_mo_85591

theorem OMA.solution : type_of% @OMA.S_mo_85591.main := by
  constructor
  · intro X _ _ _ _ _ μ ν _ _ _ _ ρ hρ
    exact indicator_test hρ
  obtain ⟨μ, D, E, hfin, hopen, hD, hE, hd, he, dis, hB, ha⟩ := dense_atoms
  obtain ⟨S, hS⟩ := exists_bad_set
  obtain ⟨U, hU⟩ := select_filters D E S hd he dis
  have hρ := strong hB ha U (fun x => (hU x).1) (fun x => (hU x).2.1)
    (fun x => (hU x).2.2.1)
  refine ⟨μ, liftAlong U, E, hfin, inferInstance, hopen, hρ, hE,
    ind_dom hE.measurableSet.nullMeasurableSet, ?_⟩
  let ν := volume.restrict (Icc (0 : ℝ) 1)
  let f := E.indicator (1 : ℝ → ℂ)
  intro hint
  have hm : NullMeasurableSet {x | liftAlong U f x ≠ 0} ν :=
    hint.aemeasurable.nullMeasurable (measurableSet_singleton (0 : ℂ)).compl
  have hout : ∀ᵐ x ∂ν, x ∉ D ∪ E := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h => not_not.mp h) ((hD.union hE).measure_zero ν)
  apply hS
  apply hm.congr
  filter_upwards [hout] with x hx
  change (liftAlong U f x ≠ 0) = (x ∈ S)
  have ht : liftAlong U f x = S.indicator (1 : ℝ → ℂ) x := by
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [(hU x).2.2.2 hx] with y hy
    by_cases h : x ∈ S
    · simp [f, h, hy.mpr h]
    · simp [f, h, mt hy.mp h]
  rw [ht]
  by_cases h : x ∈ S <;> simp [h]
