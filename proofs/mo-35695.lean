import OMAStatements.S_mo_35695

namespace KyFan35695

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

private theorem quantile_level (ν : Measure ℝ) [IsProbabilityMeasure ν] {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    sInf {x | t ≤ cdf ν x} ≤ y ↔ t ≤ cdf ν y := by
  let S : Set ℝ := {x | t ≤ cdf ν x}
  have hn : S.Nonempty := by
    obtain ⟨u, hu⟩ := Filter.nonempty_of_mem ((tendsto_order.1 (tendsto_cdf_atTop ν)).1 t ht.2)
    have hu' : t < cdf ν u := hu
    exact ⟨u, show t ≤ cdf ν u from hu'.le⟩
  have hb : BddBelow S := by
    obtain ⟨l, hl⟩ := Filter.nonempty_of_mem ((tendsto_order.1 (tendsto_cdf_atBot ν)).2 t ht.1)
    refine ⟨l, fun u hu ↦ le_of_not_gt fun h ↦ ?_⟩
    exact (not_lt_of_ge hu) ((monotone_cdf ν h.le).trans_lt hl)
  have hclosure : sInf S ∈ S := by
    have hc := ((cdf ν).right_continuous (sInf S)).mono Ioi_subset_Ici_self
    apply ge_of_tendsto hc
    refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun u hu ↦ ?_)
    obtain ⟨z, hz, hzu⟩ := exists_lt_of_csInf_lt hn hu
    exact hz.trans (monotone_cdf ν hzu.le)
  exact ⟨fun h ↦ hclosure.trans (monotone_cdf ν h), csInf_le hb⟩

theorem finiteQuantile (ν : Measure ℝ) (hfinite : IsFiniteMeasure ν) :
    ∃ Q : ℝ → ℝ, Measurable Q ∧ (volume.restrict (Ioo 0 (ν.real univ))).map Q = ν ∧
      ∀ t ∈ Ioo 0 (ν.real univ), ∀ y, (Q t ≤ y ↔ t ≤ ν.real (Iic y)) := by
  let _ := hfinite
  by_cases hzero : ν = 0
  · subst ν
    exact ⟨fun _ ↦ 0, measurable_const, by simp, by simp⟩
  let m := ν.real univ
  have hm : 0 < m := by
    change 0 < (ν univ).toReal
    exact ENNReal.toReal_pos (fun h ↦ hzero (Measure.measure_univ_eq_zero.mp h)) (by finiteness)
  let νf : FiniteMeasure ℝ := ⟨ν, hfinite⟩
  let νp : Measure ℝ := νf.normalize
  let _ : IsProbabilityMeasure νp := νf.normalize.property
  have hscale (y : ℝ) : ν.real (Iic y) = m * cdf νp y := by
    rw [cdf_eq_real]
    exact congrArg NNReal.toReal (νf.self_eq_mass_mul_normalize (Iic y))
  let Q : ℝ → ℝ := fun t ↦
    if t ∈ Ioo (0 : ℝ) m then sInf {x | t / m ≤ cdf νp x} else 0
  have hlevel (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) m) (y : ℝ) :
      Q t ≤ y ↔ t ≤ ν.real (Iic y) := by
    have hfrac : t / m ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos ht.1 hm, (div_lt_one hm).2 ht.2⟩
    dsimp only [Q]
    rw [if_pos ht, quantile_level νp hfrac, hscale, div_le_iff₀ hm, mul_comm]
  have hpre (y : ℝ) :
      Q ⁻¹' Iic y ∩ Ioo 0 m = Iic (ν.real (Iic y)) ∩ Ioo 0 m := by
    ext t
    exact ⟨fun ht ↦ ⟨(hlevel t ht.2 y).1 ht.1, ht.2⟩,
      fun ht ↦ ⟨(hlevel t ht.2 y).2 ht.1, ht.2⟩⟩
  have hmeas : Measurable Q := by
    apply measurable_of_Iic
    intro y
    rw [← inter_union_sdiff (Q ⁻¹' Iic y) (Ioo 0 m), hpre]
    apply (measurableSet_Iic.inter measurableSet_Ioo).union
    by_cases hy : 0 ≤ y
    · have he : Q ⁻¹' Iic y \ Ioo 0 m = (Ioo 0 m)ᶜ := by
        ext t
        change (Q t ≤ y ∧ t ∉ Ioo 0 m) ↔ t ∉ Ioo 0 m
        exact ⟨fun ht ↦ ht.2, fun ht ↦ ⟨by simpa only [Q, if_neg ht] using hy, ht⟩⟩
      rw [he]
      exact measurableSet_Ioo.compl
    · have he : Q ⁻¹' Iic y \ Ioo 0 m = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have ht' : Q t ≤ y := ht.1
        exact hy (by simpa only [Q, if_neg ht.2] using ht')
      rw [he]
      exact MeasurableSet.empty
  refine ⟨Q, hmeas, ?_, hlevel⟩
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply (hmeas measurableSet_Iic),
    hpre]
  have hmass : ν.real (Iic y) ≤ m := measureReal_mono (subset_univ _)
  have hvol : volume (Iic (ν.real (Iic y)) ∩ Ioo 0 m) = ENNReal.ofReal (ν.real (Iic y)) := by
    rcases hmass.lt_or_eq with hlt | heq
    · have he : Iic (ν.real (Iic y)) ∩ Ioo 0 m = Ioc 0 (ν.real (Iic y)) := by
        ext t
        simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun ht ↦ ⟨ht.2.1, ht.1⟩, fun ht ↦ ⟨ht.2, ht.1, ht.2.trans_lt hlt⟩⟩
      rw [he, Real.volume_Ioc, sub_zero]
    · rw [heq, inter_eq_right.mpr (fun t ht ↦ ht.2.le), Real.volume_Ioo, sub_zero]
  rw [hvol, measureReal_def, ENNReal.ofReal_toReal (by finiteness)]

end KyFan35695

namespace KyFan35695

open OMA.S_mo_35695 MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem lamProbability : IsProbabilityMeasure lam where
  measure_univ := by simp [lam, Real.volume_Ioo]

private def tailEvent (Z : ℝ → ℝ) (e : ℝ) : Set ℝ :=
  {x | e ≤ |x - Z x|}

private def stripe (t : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 - p.2| ≤ t}

private theorem stripeClosed (t : ℝ) : IsClosed (stripe t) :=
  isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const

private theorem tailAtOne (Z : ℝ → ℝ) : lam (tailEvent Z 1) ≤ 1 := by
  let := lamProbability
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

private theorem graphMapMeasurable (Z : ℝ → ℝ) (hZ : Measurable Z) :
    Measurable (fun x => (x, Z x)) :=
  measurable_id.prodMk hZ

private noncomputable def graphLaw (Z : ℝ → ℝ) (hZ : Measurable Z) :
    ProbabilityMeasure (ℝ × ℝ) :=
  letI := lamProbability
  ⟨lam.map (fun x => (x, Z x)), Measure.isProbabilityMeasure_map
    (graphMapMeasurable Z hZ).aemeasurable⟩

private theorem graphLaw_fst (Z : ℝ → ℝ) (hZ : Measurable Z) :
    (graphLaw Z hZ : Measure (ℝ × ℝ)).map Prod.fst = lam := by
  change (lam.map fun x => (x, Z x)).map Prod.fst = lam
  rw [Measure.map_map measurable_fst (graphMapMeasurable Z hZ)]
  exact Measure.map_id

private theorem graphLaw_snd (Z : ℝ → ℝ) (hZ : Measurable Z) :
    (graphLaw Z hZ : Measure (ℝ × ℝ)).map Prod.snd = lam.map Z := by
  change (lam.map fun x => (x, Z x)).map Prod.snd = lam.map Z
  rw [Measure.map_map measurable_snd (graphMapMeasurable Z hZ)]
  rfl

private theorem graphLaw_stripe (Z : ℝ → ℝ) (hZ : Measurable Z) {e t : ℝ}
    (he : 0 ≤ e) (het : e ≤ t) (htail : lam (tailEvent Z e) ≤ ENNReal.ofReal e) :
    ENNReal.ofReal (1 - e) ≤ (graphLaw Z hZ : Measure (ℝ × ℝ)) (stripe t) := by
  let := lamProbability
  have ht : MeasurableSet (tailEvent Z e) :=
    measurableSet_le measurable_const (measurable_id.sub hZ).abs
  have hsub : (tailEvent Z e)ᶜ ⊆ (fun x => (x, Z x)) ⁻¹' stripe t := by
    intro x hx
    change ¬ e ≤ |x - Z x| at hx
    change |x - Z x| ≤ t
    exact (lt_of_not_ge hx).le.trans het
  rw [ENNReal.ofReal_sub 1 he, ENNReal.ofReal_one]
  change 1 - ENNReal.ofReal e ≤ (lam.map fun x => (x, Z x)) (stripe t)
  rw [Measure.map_apply (graphMapMeasurable Z hZ) (stripeClosed t).measurableSet]
  calc
    1 - ENNReal.ofReal e ≤ 1 - lam (tailEvent Z e) := tsub_le_tsub_left htail _
    _ = lam (tailEvent Z e)ᶜ := by rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    _ ≤ _ := measure_mono hsub

private theorem tightCouplings {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (γ : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (h₁ : ∀ n, (γ n : Measure (ℝ × ℝ)).map Prod.fst = ν₁)
    (h₂ : ∀ n, (γ n : Measure (ℝ × ℝ)).map Prod.snd = ν₂) :
    IsTightMeasureSet
      {((ρ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) | ρ ∈ range γ} := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr ?_
  intro e he
  obtain ⟨K₁, hK₁, hν₁⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ν₁)) (e / 2) (ENNReal.half_pos he.ne')
  obtain ⟨K₂, hK₂, hν₂⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ν₂)) (e / 2) (ENNReal.half_pos he.ne')
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ Prod.fst ⁻¹' K₁ᶜ ∪ Prod.snd ⁻¹' K₂ᶜ := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_prod] at hp
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff]
    tauto
  calc
    (γ n : Measure (ℝ × ℝ)) (K₁ ×ˢ K₂)ᶜ
      ≤ (γ n : Measure (ℝ × ℝ)) (Prod.fst ⁻¹' K₁ᶜ ∪ Prod.snd ⁻¹' K₂ᶜ) := measure_mono hsub
    _ ≤ (γ n : Measure (ℝ × ℝ)) (Prod.fst ⁻¹' K₁ᶜ) +
        (γ n : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' K₂ᶜ) := measure_union_le _ _
    _ = ν₁ K₁ᶜ + ν₂ K₂ᶜ := by
      rw [← Measure.map_apply measurable_fst hK₁.isClosed.measurableSet.compl,
        ← Measure.map_apply measurable_snd hK₂.isClosed.measurableSet.compl, h₁, h₂]
    _ ≤ e / 2 + e / 2 := add_le_add (hν₁ ν₁ (by simp)) (hν₂ ν₂ (by simp))
    _ = e := ENNReal.add_halves e

private theorem limitMarginal (γ : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (ρ : ProbabilityMeasure (ℝ × ℝ)) (hlim : Tendsto γ atTop (𝓝 ρ))
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (m : ProbabilityMeasure ℝ)
    (hm : ∀ n, (γ n : Measure (ℝ × ℝ)).map f = (m : Measure ℝ)) :
    (ρ : Measure (ℝ × ℝ)).map f = (m : Measure ℝ) := by
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous γ ρ hlim hf
  have h₂ : ∀ n, (γ n).map hf.measurable.aemeasurable = m :=
    fun n => ProbabilityMeasure.toMeasure_injective (hm n)
  have h₃ : Tendsto (fun n => (γ n).map hf.measurable.aemeasurable) atTop (𝓝 m) := by
    simpa only [h₂] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => m) atTop (𝓝 m))
  exact congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ))
    (tendsto_nhds_unique h₁ h₃)

private noncomputable def radii (r : ℝ) (n : ℕ) : ℝ := r + 1 / ((n : ℝ) + 1)

private theorem radii_pos (r : ℝ) (n : ℕ) : r < radii r n :=
  lt_add_of_pos_right _ (by positivity)

private theorem radii_tendsto (r : ℝ) : Tendsto (radii r) atTop (𝓝 r) := by
  change Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r)
  simpa only [add_zero] using tendsto_const_nhds.add
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private theorem radii_antitone (r : ℝ) : Antitone (radii r) := by
  intro a b hab
  dsimp [radii]
  apply add_le_add_right
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)

private theorem limitStripe (γ : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (ρ : ProbabilityMeasure (ℝ × ℝ)) (hlim : Tendsto γ atTop (𝓝 ρ))
    (e : ℕ → ℝ) (r : ℝ) (he : Tendsto e atTop (𝓝 r))
    (hm : ∀ n t, e n ≤ t → ENNReal.ofReal (1 - e n) ≤ (γ n : Measure (ℝ × ℝ)) (stripe t)) :
    ENNReal.ofReal (1 - r) ≤ (ρ : Measure (ℝ × ℝ)) (stripe r) := by
  have hmass : ∀ t, r < t → ENNReal.ofReal (1 - r) ≤ (ρ : Measure (ℝ × ℝ)) (stripe t) := by
    intro t ht
    have hevent : ∀ᶠ n in atTop, ENNReal.ofReal (1 - e n) ≤
        (γ n : Measure (ℝ × ℝ)) (stripe t) :=
      (he.eventually_lt_const ht).mono fun n hn => hm n t hn.le
    have hsmall : Tendsto (fun n => ENNReal.ofReal (1 - e n)) atTop
        (𝓝 (ENNReal.ofReal (1 - r))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub he)
    calc
      ENNReal.ofReal (1 - r) = atTop.limsup (fun n : ℕ => ENNReal.ofReal (1 - e n)) :=
        hsmall.limsup_eq.symm
      _ ≤ atTop.limsup (fun n : ℕ => (γ n : Measure (ℝ × ℝ)) (stripe t)) :=
        Filter.limsup_le_limsup hevent
      _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (stripeClosed t)
  have hanti : Antitone (fun n => stripe (radii r n)) :=
    fun a b hab p hp => le_trans hp (radii_antitone r hab)
  have hi : (⋂ n, stripe (radii r n)) = stripe r := by
    ext p
    simp only [mem_iInter, stripe, mem_ofPred_eq]
    exact ⟨fun h => ge_of_tendsto' (radii_tendsto r) h, fun h n => h.trans (radii_pos r n).le⟩
  rw [← hi, hanti.measure_iInter
    (fun n => (stripeClosed (radii r n)).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n => hmass (radii r n) (radii_pos r n)

theorem optimalCoupling (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hex : ∃ Z, Measurable Z ∧ lam.map Z = μ) :
    ∃ (r : ℝ) (γ : Measure (ℝ × ℝ)), 0 ≤ r ∧ r ≤ 1 ∧ IsProbabilityMeasure γ ∧
      γ.map Prod.fst = lam ∧ γ.map Prod.snd = μ ∧
      ENNReal.ofReal (1 - r) ≤ γ {p | |p.1 - p.2| ≤ r} ∧
      ∀ Z, Measurable Z → lam.map Z = μ → r ≤ kyFan id Z := by
  let := lamProbability
  let E : Set ℝ := {e | 0 < e ∧ ∃ Z : ℝ → ℝ, Measurable Z ∧
    lam.map Z = μ ∧ lam (tailEvent Z e) ≤ ENNReal.ofReal e}
  let r := sInf E
  have hE₁ : 1 ∈ E := by
    obtain ⟨Z, hZ, hμ⟩ := hex
    exact ⟨zero_lt_one, Z, hZ, hμ, by simpa using tailAtOne Z⟩
  have hEb : BddBelow E := ⟨0, fun _ h => h.1.le⟩
  have hr₀ : 0 ≤ r := le_csInf ⟨1, hE₁⟩ (fun _ h => h.1.le)
  have hr₁ : r ≤ 1 := csInf_le hEb hE₁
  have hopt Z (hZ : Measurable Z) (hμ : lam.map Z = μ) : r ≤ kyFan id Z := by
    unfold kyFan
    refine le_csInf ⟨1, zero_lt_one, by simpa [tailEvent, id] using tailAtOne Z⟩ ?_
    intro e he
    exact csInf_le hEb ⟨he.1, Z, hZ, hμ, he.2⟩
  have hex' (n : ℕ) : ∃ e, e ∈ E ∧ e < radii r n :=
    exists_lt_of_csInf_lt ⟨1, hE₁⟩ (radii_pos r n)
  choose e he hclose using hex'
  choose Z hZ hμ ht using fun n => (he n).2
  let γ (n : ℕ) : ProbabilityMeasure (ℝ × ℝ) := graphLaw (Z n) (hZ n)
  have hg₁ n : (γ n : Measure (ℝ × ℝ)).map Prod.fst = lam := graphLaw_fst (Z n) (hZ n)
  have hg₂ n : (γ n : Measure (ℝ × ℝ)).map Prod.snd = μ :=
    (graphLaw_snd (Z n) (hZ n)).trans (hμ n)
  have he₀ : Tendsto e atTop (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (radii_tendsto r)
      (fun n => csInf_le hEb (he n)) (fun n => (hclose n).le)
  have hc : IsCompact (closure (range γ)) :=
    isCompact_closure_of_isTightMeasureSet (tightCouplings γ hg₁ hg₂)
  obtain ⟨ρ, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hlim₁ := limitMarginal (γ ∘ φ) ρ hlim continuous_fst
    (⟨lam, lamProbability⟩ : ProbabilityMeasure ℝ) (fun n => hg₁ (φ n))
  have hlim₂ := limitMarginal (γ ∘ φ) ρ hlim continuous_snd
    (⟨μ, inferInstance⟩ : ProbabilityMeasure ℝ) (fun n => hg₂ (φ n))
  have hlimStripe := limitStripe (γ ∘ φ) ρ hlim (e ∘ φ) r (he₀.comp hφ.tendsto_atTop)
    (fun n _ hs => graphLaw_stripe (Z (φ n)) (hZ (φ n)) (he (φ n)).1.le hs (ht (φ n)))
  exact ⟨r, ρ, hr₀, hr₁, inferInstance, hlim₁, hlim₂, hlimStripe, hopt⟩

end KyFan35695

namespace KyFan35695

open MeasureTheory Set
open OMA.S_mo_35695 (lam)

private theorem map_sub_interval (a m : ℝ) :
    (volume.restrict (Ioo a (a + m))).map (fun x => x - a) =
      volume.restrict (Ioo 0 m) := by
  have ht : MeasurePreserving (fun x : ℝ => x - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)
  have hh : (fun x : ℝ => x - a) ⁻¹' Ioo 0 m = Ioo a (a + m) := by
    ext x
    change (0 < x - a ∧ x - a < m) ↔ (a < x ∧ x < a + m)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simpa only [hh] using (ht.restrict_preimage (s := Ioo 0 m) measurableSet_Ioo).map_eq

private theorem shifted_map {ν : Measure ℝ} {Q : ℝ → ℝ} (hQ : Measurable Q)
    (hmap : (volume.restrict (Ioo 0 (ν.real univ))).map Q = ν) (a : ℝ) :
    (volume.restrict (Ioo a (a + ν.real univ))).map (fun x => Q (x - a)) = ν := by
  have hm : Measurable (fun x : ℝ => x - a) := by fun_prop
  rw [show (fun x => Q (x - a)) = Q ∘ (fun x => x - a) from rfl,
    ← Measure.map_map hQ hm, map_sub_interval, hmap]

private theorem restrict_Ioo_add_adjacent {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (volume : Measure ℝ).restrict (Ioo a b) + volume.restrict (Ioo b c) =
      volume.restrict (Ioo a c) := by
  simp only [restrict_Ioo_eq_restrict_Ioc]
  rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hab hbc]

private theorem mapped_restrictions {γ : Measure (ℝ × ℝ)} {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    (γ.restrict S).map Prod.snd + (γ.restrict Sᶜ).map Prod.snd = γ.map Prod.snd := by
  rw [← Measure.map_add _ _ measurable_snd, Measure.restrict_add_restrict_compl hS]

/-- A deterministic rearrangement within a short source interval preserves its target marginal
and retains at least the original coupling's mass within the closed tolerance band. -/
theorem roundBlock
    (hQ : ∀ ν : Measure ℝ, IsFiniteMeasure ν →
      ∃ Q : ℝ → ℝ, Measurable Q ∧
        (volume.restrict (Ioo 0 (ν.real univ))).map Q = ν ∧
        ∀ t ∈ Ioo 0 (ν.real univ), ∀ y, (Q t ≤ y ↔ t ≤ ν.real (Iic y)))
    (γ : Measure (ℝ × ℝ)) [IsFiniteMeasure γ] (hγ : γ.map Prod.fst = lam)
    {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hlen : b - a ≤ 2 * r) :
    ∃ Y : ℝ → ℝ, Measurable Y ∧
      (volume.restrict (Ioo a b)).map Y =
        (γ.restrict (Prod.fst ⁻¹' Ioo a b)).map Prod.snd ∧
      γ ((Prod.fst ⁻¹' Ioo a b) ∩ {p | |p.1 - p.2| ≤ r}) ≤
        (volume.restrict (Ioo a b)) {x | |x - Y x| ≤ r} := by
  classical
  let c : ℝ := (a + b) / 2
  let I : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo a b
  let band : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ r}
  let low : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iic c
  let g := γ.restrict I
  let G := g.restrict band
  let νL := (G.restrict low).map Prod.snd
  let νH := (G.restrict lowᶜ).map Prod.snd
  let νB := (g.restrict bandᶜ).map Prod.snd

  have hI : MeasurableSet I := measurable_fst measurableSet_Ioo
  have hband : MeasurableSet band := measurableSet_le (by fun_prop) measurable_const
  have hlow : MeasurableSet low := measurable_snd measurableSet_Iic
  have hsplit : (volume : Measure ℝ).restrict (Ioo a b) = g.map Prod.fst := by
    have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := by
      intro x hx
      exact ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    dsimp only [g, I]
    rw [← Measure.restrict_map measurable_fst measurableSet_Ioo, hγ,
      lam, Measure.restrict_restrict_of_subset hsub]

  have hgoodSplit : νL + νH = G.map Prod.snd := mapped_restrictions hlow
  have hallSplit : (νL + νH) + νB = g.map Prod.snd := by
    rw [hgoodSplit]
    exact mapped_restrictions hband

  let l : ℝ := νL.real univ
  let h : ℝ := νH.real univ
  let m : ℝ := νB.real univ
  let d := a + l
  let e := b - h
  have hllen : 0 ≤ l := ENNReal.toReal_nonneg
  have hhlen : 0 ≤ h := ENNReal.toReal_nonneg
  have hmlen : 0 ≤ m := ENNReal.toReal_nonneg
  have hbalance : l + h + m = b - a := by
    have hh := congrArg (fun (μ : Measure ℝ) => μ.real univ) hallSplit
    change ((νL + νH) + νB).real univ = (g.map Prod.snd).real univ at hh
    have hvol := congrArg (fun (μ : Measure ℝ) => μ.real univ) hsplit
    change (volume.restrict (Ioo a b)).real univ = (g.map Prod.fst).real univ at hvol
    rw [map_measureReal_apply measurable_fst MeasurableSet.univ,
      measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hvol
    have hsum : l + h + m = g.real univ := by
      change νL.real univ + νH.real univ + νB.real univ = g.real univ
      rw [← measureReal_add_apply (μ₁ := νL) (μ₂ := νH),
        ← measureReal_add_apply (μ₁ := νL + νH) (μ₂ := νB), hh,
        map_measureReal_apply measurable_snd MeasurableSet.univ, preimage_univ]
    simpa only [preimage_univ] using hsum.trans hvol.symm

  have had : a ≤ d := by dsimp [d]; linarith
  have hde : d ≤ e := by dsimp [d, e]; linarith
  have heb : e ≤ b := by dsimp [e]; linarith
  have hem : e = d + m := by dsimp [d, e]; linarith
  have hbh : b = e + h := by dsimp [e]; ring

  obtain ⟨QL, hQL, hLmap, hLquant⟩ := hQ νL inferInstance
  obtain ⟨QH, hQH, hHmap, hHquant⟩ := hQ νH inferInstance
  obtain ⟨QB, hQB, hBmap, _⟩ := hQ νB inferInstance
  let YL := fun x => QL (x - a)
  let YH := fun x => QH (x - e)
  let YB := fun x => QB (x - d)
  have hYL : Measurable YL := by dsimp [YL]; fun_prop
  have hYH : Measurable YH := by dsimp [YH]; fun_prop
  have hYB : Measurable YB := by dsimp [YB]; fun_prop
  have hYLM : (volume.restrict (Ioo a d)).map YL = νL :=
    shifted_map hQL hLmap a
  have hYHM : (volume.restrict (Ioo e b)).map YH = νH := by
    rw [hbh]
    exact shifted_map hQH hHmap e
  have hYBM : (volume.restrict (Ioo d e)).map YB = νB := by
    rw [hem]
    exact shifted_map hQB hBmap d

  have hLc : νL.real (Iic c) = l := by
    simp only [l, νL, map_measureReal_apply measurable_snd measurableSet_Iic,
      map_measureReal_apply measurable_snd MeasurableSet.univ, preimage_univ,
      measureReal_restrict_apply_univ,
      measureReal_restrict_apply (measurable_snd measurableSet_Iic)]
    rw [show Prod.snd ⁻¹' Iic c ∩ low = low from inter_self _]
  have hHc : νH.real (Iic c) = 0 := by
    dsimp only [νH]
    rw [map_measureReal_apply measurable_snd measurableSet_Iic,
      measureReal_restrict_apply (measurable_snd measurableSet_Iic)]
    change G.real (low ∩ lowᶜ) = 0
    rw [inter_compl_self, measureReal_empty]

  have hLbound (y : ℝ) : νL.real (Iic y) ≤ max 0 (y + r - a) := by
    have hmain : νL (Iic y) ≤ volume (Ioc a (y+r)) := by
      dsimp only [νL, G, g]
      rw [Measure.map_apply measurable_snd measurableSet_Iic,
        Measure.restrict_apply (measurable_snd measurableSet_Iic),
        Measure.restrict_apply ((measurable_snd measurableSet_Iic).inter hlow),
        Measure.restrict_apply (((measurable_snd measurableSet_Iic).inter hlow).inter hband)]
      calc
        γ (((Prod.snd ⁻¹' Iic y ∩ low) ∩ band) ∩ I) ≤ γ (Prod.fst ⁻¹' Ioc a (y+r)) := by
          apply measure_mono
          rintro p ⟨⟨⟨hy, _⟩, hp⟩, hpi⟩
          change p.2 ≤ y at hy
          change |p.1 - p.2| ≤ r at hp
          change a < p.1 ∧ p.1 < b at hpi
          change a < p.1 ∧ p.1 ≤ y+r
          exact ⟨hpi.1, by linarith [(abs_le.mp hp).2]⟩
        _ = lam (Ioc a (y+r)) := by
          rw [← hγ, Measure.map_apply measurable_fst measurableSet_Ioc]
        _ ≤ volume (Ioc a (y+r)) := Measure.restrict_le_self _
    rw [Real.volume_Ioc] at hmain
    simpa only [measureReal_def, ENNReal.toReal_ofReal', max_comm] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain)

  have hHbound (y : ℝ) : νH.real (Ioi y) ≤ max 0 (b - (y-r)) := by
    have hmain : νH (Ioi y) ≤ volume (Ioo (y-r) b) := by
      dsimp only [νH, G, g]
      rw [Measure.map_apply measurable_snd measurableSet_Ioi,
        Measure.restrict_apply (measurable_snd measurableSet_Ioi),
        Measure.restrict_apply ((measurable_snd measurableSet_Ioi).inter hlow.compl),
        Measure.restrict_apply (((measurable_snd measurableSet_Ioi).inter hlow.compl).inter hband)]
      calc
        γ (((Prod.snd ⁻¹' Ioi y ∩ lowᶜ) ∩ band) ∩ I) ≤ γ (Prod.fst ⁻¹' Ioo (y-r) b) := by
          apply measure_mono
          rintro p ⟨⟨⟨hy, _⟩, hp⟩, hpi⟩
          change y < p.2 at hy
          change |p.1 - p.2| ≤ r at hp
          change a < p.1 ∧ p.1 < b at hpi
          change y-r < p.1 ∧ p.1 < b
          exact ⟨by linarith [(abs_le.mp hp).1], hpi.2⟩
        _ = lam (Ioo (y-r) b) := by
          rw [← hγ, Measure.map_apply measurable_fst measurableSet_Ioo]
        _ ≤ volume (Ioo (y-r) b) := Measure.restrict_le_self _
    rw [Real.volume_Ioo] at hmain
    simpa only [measureReal_def, ENNReal.toReal_ofReal', max_comm] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain)

  have hYvalidL (x : ℝ) (hx : x ∈ Ioo a d) : |x - YL x| ≤ r := by
    have hxt : x - a ∈ Ioo (0 : ℝ) (νL.real univ) := by
      change x - a ∈ Ioo (0 : ℝ) l
      exact ⟨by linarith [hx.1], by linarith [show x < a + l from hx.2]⟩
    have hcorner : YL x ≤ c := (hLquant _ hxt c).2
      (by rw [hLc]; exact hxt.2.le)
    have hleft : x - YL x ≤ r := by
      have hq := (hLquant _ hxt (YL x)).1 (le_rfl : YL x ≤ YL x)
      have hs := hq.trans (hLbound (YL x))
      rcases le_total (YL x + r - a) 0 with hneg | hpos
      · rw [max_eq_left hneg] at hs
        exact False.elim ((not_le_of_gt hxt.1) hs)
      · rw [max_eq_right hpos] at hs
        linarith
    exact abs_le.mpr ⟨by dsimp [c] at hcorner; linarith [hx.1], hleft⟩

  have hYvalidH (x : ℝ) (hx : x ∈ Ioo e b) : |x - YH x| ≤ r := by
    have hxt : x - e ∈ Ioo (0 : ℝ) (νH.real univ) := by
      change x - e ∈ Ioo (0 : ℝ) h
      exact ⟨by linarith [hx.1], by linarith [hx.2, hbh]⟩
    have hcorner : c < YH x := by
      by_contra! hle
      have hq := (hHquant _ hxt c).1 hle
      rw [hHc] at hq
      exact (not_le_of_gt hxt.1) hq
    have htail := hHbound (x+r)
    rw [show x+r-r = x by ring, max_eq_right (sub_nonneg.mpr hx.2.le)] at htail
    have hcomp := measureReal_add_measureReal_compl (μ := νH) (s := Iic (x+r)) measurableSet_Iic
    rw [compl_Iic] at hcomp
    have hq : x - e ≤ νH.real (Iic (x+r)) := by
      change νH.real (Iic (x+r)) + νH.real (Ioi (x+r)) = h at hcomp
      linarith [hbh]
    have hcoord := (hHquant _ hxt (x+r)).2 hq
    exact abs_le.mpr ⟨by change YH x ≤ x+r at hcoord; linarith,
      by dsimp [c] at hcorner; linarith [hx.2]⟩

  let Y := (Ioo a d).piecewise YL ((Ioo e b).piecewise YH YB)
  have hY : Measurable Y := hYL.piecewise measurableSet_Ioo (hYH.piecewise measurableSet_Ioo hYB)
  have hYL_eq {x : ℝ} (hx : x ∈ Ioo a d) : Y x = YL x := by simp [Y, hx]
  have hYH_eq {x : ℝ} (hx : x ∈ Ioo e b) : Y x = YH x := by
    have hno : x ∉ Ioo a d := fun h' => (not_lt_of_ge (hde.trans hx.1.le)) h'.2
    simp [Y, hx, hno]
  have hYB_eq {x : ℝ} (hx : x ∈ Ioo d e) : Y x = YB x := by
    have hnoL : x ∉ Ioo a d := fun h' => (not_lt_of_ge hx.1.le) h'.2
    have hnoH : x ∉ Ioo e b := fun h' => (not_lt_of_ge hx.2.le) h'.1
    simp [Y, hnoL, hnoH]
  have hYLS : (volume.restrict (Ioo a d)).map Y = νL := by
    rw [Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono (fun _ h => hYL_eq h)), hYLM]
  have hYHS : (volume.restrict (Ioo e b)).map Y = νH := by
    rw [Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono (fun _ h => hYH_eq h)), hYHM]
  have hYBS : (volume.restrict (Ioo d e)).map Y = νB := by
    rw [Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono (fun _ h => hYB_eq h)), hYBM]
  have hpieces : volume.restrict (Ioo a d) + volume.restrict (Ioo e b) +
      volume.restrict (Ioo d e) = volume.restrict (Ioo a b) := by
    rw [add_right_comm, restrict_Ioo_add_adjacent had hde, restrict_Ioo_add_adjacent (had.trans hde) heb]

  refine ⟨Y, hY, ?_, ?_⟩
  · rw [← hpieces, Measure.map_add _ _ hY, Measure.map_add _ _ hY, hYLS, hYHS, hYBS]
    exact hallSplit

  let good := {x | |x - Y x| ≤ r}
  have hgood : MeasurableSet good := measurableSet_le (measurable_id.sub hY).abs measurable_const
  have hsubL : Ioo a d ⊆ good := fun x hx => by
    change |x - Y x| ≤ r
    rw [hYL_eq hx]
    exact hYvalidL x hx
  have hsubH : Ioo e b ⊆ good := fun x hx => by
    change |x - Y x| ≤ r
    rw [hYH_eq hx]
    exact hYvalidH x hx
  have hgotL : (volume.restrict (Ioo a d)) good = νL univ := by
    rw [← hYLS, Measure.map_apply hY MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.restrict_apply hgood, inter_eq_right.mpr hsubL]
  have hgotH : (volume.restrict (Ioo e b)) good = νH univ := by
    rw [← hYHS, Measure.map_apply hY MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.restrict_apply hgood, inter_eq_right.mpr hsubH]
  have hgot : γ (I ∩ band) = νL univ + νH univ := by
    rw [← Measure.add_apply, hgoodSplit, Measure.map_apply measurable_snd MeasurableSet.univ,
      preimage_univ]
    change γ (I ∩ band) = ((γ.restrict I).restrict band) univ
    rw [Measure.restrict_apply_univ, Measure.restrict_apply hband, inter_comm]
  change γ (I ∩ band) ≤ volume.restrict (Ioo a b) good
  rw [hgot, ← hpieces, Measure.add_apply, Measure.add_apply, hgotL, hgotH]
  exact le_self_add

end KyFan35695

namespace KyFan35695

open MeasureTheory Set Filter OMA.S_mo_35695

private def strip (r : ℝ) : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ r}

private theorem measurableSet_strip (r : ℝ) : MeasurableSet (strip r) :=
  (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet

private def good (r : ℝ) (Y : ℝ → ℝ) : Set ℝ := {x | |x - Y x| ≤ r}

private theorem good_congr {ν : Measure ℝ} {r : ℝ} {Y Z : ℝ → ℝ}
    (h : Y =ᵐ[ν] Z) : ν (good r Y) = ν (good r Z) := by
  apply measure_congr
  filter_upwards [h] with x hx
  change (|x - Y x| ≤ r) = (|x - Z x| ≤ r)
  rw [hx]

private def roundsOn (γ : Measure (ℝ × ℝ)) (r : ℝ) (S : Set ℝ) : Prop :=
  ∃ Y : ℝ → ℝ, Measurable Y ∧
    (volume.restrict S).map Y = (γ.restrict (Prod.fst ⁻¹' S)).map Prod.snd ∧
    (γ.restrict (Prod.fst ⁻¹' S)) (strip r) ≤ (volume.restrict S) (good r Y)

private theorem roundsOn_union {γ : Measure (ℝ × ℝ)} {r : ℝ} {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T)
    (hYS : roundsOn γ r S) (hYT : roundsOn γ r T) : roundsOn γ r (S ∪ T) := by
  classical
  obtain ⟨YS, hYS, hmapS, hmassS⟩ := hYS
  obtain ⟨YT, hYT, hmapT, hmassT⟩ := hYT
  let Y := S.piecewise YS YT
  have hY : Measurable Y := hYS.piecewise hS hYT
  have hYeqS : Y =ᵐ[volume.restrict S] YS := by
    filter_upwards [ae_restrict_mem hS] with x hx
    exact Set.piecewise_eq_of_mem S YS YT hx
  have hYeqT : Y =ᵐ[volume.restrict T] YT := by
    filter_upwards [ae_restrict_mem hT] with x hx
    exact Set.piecewise_eq_of_notMem S YS YT (fun hxS ↦ disjoint_left.mp hST hxS hx)
  have hγsplit : γ.restrict (Prod.fst ⁻¹' (S ∪ T)) =
      γ.restrict (Prod.fst ⁻¹' S) + γ.restrict (Prod.fst ⁻¹' T) := by
    rw [preimage_union, Measure.restrict_union (hST.preimage _) (measurable_fst hT)]
  refine ⟨Y, hY, ?_, ?_⟩
  · rw [Measure.restrict_union hST hT, Measure.map_add _ _ hY, Measure.map_congr hYeqS,
      Measure.map_congr hYeqT, hmapS, hmapT, hγsplit, Measure.map_add _ _ measurable_snd]
  · rw [hγsplit, Measure.restrict_union hST hT, Measure.add_apply, Measure.add_apply,
      good_congr hYeqS, good_congr hYeqT]
    exact add_le_add hmassS hmassT

private theorem restrict_fst_Ioo_eq_Ioc (γ : Measure (ℝ × ℝ))
    (hγ : γ.map Prod.fst = lam) (a b : ℝ) :
    γ.restrict (Prod.fst ⁻¹' Ioo a b) = γ.restrict (Prod.fst ⁻¹' Ioc a b) := by
  apply Measure.restrict_congr_set
  have h : Ioo a b =ᵐ[γ.map Prod.fst] Ioc a b := by
    rw [hγ]
    unfold lam
    exact Ioo_ae_eq_Ioc
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem roundCoupling (γ : Measure (ℝ × ℝ)) (hγ : γ.map Prod.fst = lam)
    (r : ℝ) (hr : 0 < r)
    (hblock : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 2 * r →
      ∃ Y : ℝ → ℝ, Measurable Y ∧
        (volume.restrict (Ioo a b)).map Y =
          (γ.restrict (Prod.fst ⁻¹' Ioo a b)).map Prod.snd ∧
        γ ((Prod.fst ⁻¹' Ioo a b) ∩ {p | |p.1 - p.2| ≤ r}) ≤
          (volume.restrict (Ioo a b)) {x | |x - Y x| ≤ r}) :
    ∃ Y : ℝ → ℝ, Measurable Y ∧ lam.map Y = γ.map Prod.snd ∧
      γ {p | |p.1 - p.2| ≤ r} ≤ lam {x | |x - Y x| ≤ r} := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 2 * r by positivity)
  let N := n + 1
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.succ_pos n
  let cut (i : ℕ) : ℝ := (i : ℝ) / (N : ℝ)
  have hcut₀ : cut 0 = 0 := by simp [cut]
  have hcut₁ : cut N = 1 := by simp [cut, hN.ne']
  have hcutmono : Monotone cut := fun i j hij ↦
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hN.le
  have hwidth (i : ℕ) : cut (i + 1) - cut i ≤ 2 * r := by
    have h : cut (i + 1) - cut i = 1 / (N : ℝ) := by
      simp only [cut, Nat.cast_add, Nat.cast_one]
      ring
    rw [h]
    simpa [N] using hn.le
  have hblocks (i : ℕ) (hi : i ≤ N) : roundsOn γ r (Ioc 0 (cut i)) := by
    induction i with
    | zero =>
      refine ⟨fun _ ↦ 0, measurable_const, ?_, ?_⟩ <;> simp [hcut₀]
    | succ i ih =>
      have hleft : 0 ≤ cut i := by simpa only [hcut₀] using hcutmono (Nat.zero_le i)
      have hab : cut i ≤ cut (i + 1) := hcutmono (Nat.le_succ _)
      have hright : cut (i + 1) ≤ 1 := by simpa only [hcut₁] using hcutmono hi
      obtain ⟨V, hV, hVmap, hVmass⟩ :=
        hblock (cut i) (cut (i + 1)) hleft hab hright (hwidth i)
      have hv_restrict : volume.restrict (Ioo (cut i) (cut (i + 1))) =
          volume.restrict (Ioc (cut i) (cut (i + 1))) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc
      have hγ_restrict := restrict_fst_Ioo_eq_Ioc γ hγ (cut i) (cut (i + 1))
      have hsecond : roundsOn γ r (Ioc (cut i) (cut (i + 1))) := by
        refine ⟨V, hV, ?_, ?_⟩
        · simpa only [hv_restrict, hγ_restrict] using hVmap
        · rw [← hv_restrict, ← hγ_restrict, Measure.restrict_apply (measurableSet_strip r), inter_comm]
          exact hVmass
      have hboth := roundsOn_union measurableSet_Ioc measurableSet_Ioc
        (Ioc_disjoint_Ioc_of_le le_rfl) (ih (Nat.le_of_succ_le hi)) hsecond
      simpa only [Ioc_union_Ioc_eq_Ioc hleft hab] using hboth
  obtain ⟨Y, hY, hYmap, hYgood⟩ := hblocks N le_rfl
  rw [hcut₁] at hYmap hYgood
  have hfull : γ.restrict (Prod.fst ⁻¹' Ioc (0 : ℝ) 1) = γ := by
    apply Measure.restrict_eq_self_of_ae_mem
    have h : ∀ᵐ x ∂γ.map Prod.fst, x ∈ Ioc (0 : ℝ) 1 := by
      rw [hγ]
      exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hlam : volume.restrict (Ioc (0 : ℝ) 1) = lam :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [hfull, hlam] at hYmap hYgood
  exact ⟨Y, hY, hYmap, hYgood⟩

end KyFan35695

namespace KyFan35695

open OMA.S_mo_35695 MeasureTheory Set Filter
open scoped ENNReal

theorem law_eq_of_diagonal (γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure γ]
    (h : 1 ≤ γ {p | |p.1 - p.2| ≤ 0}) : γ.map Prod.fst = γ.map Prod.snd := by
  let D : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ 0}
  have hD : MeasurableSet D :=
    measurableSet_le (measurable_fst.sub measurable_snd).abs measurable_const
  have hD₁ : γ D = 1 := le_antisymm
    ((measure_mono (subset_univ _)).trans_eq measure_univ) h
  have hDae : ∀ᵐ p ∂γ, p ∈ D := (mem_ae_iff_prob_eq_one hD).mpr hD₁
  apply Measure.map_congr
  filter_upwards [hDae] with p hp
  change |p.1 - p.2| ≤ 0 at hp
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hp (abs_nonneg _)))

theorem kyFan_le_of_good (Y : ℝ → ℝ) (hY : Measurable Y) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hb : ENNReal.ofReal (1 - r) ≤ lam {x | |x - Y x| ≤ r}) : kyFan id Y ≤ r := by
  let : IsProbabilityMeasure lam := ⟨by simp [lam, Real.volume_Ioo]⟩
  let G : Set ℝ := {x | |x - Y x| ≤ r}
  have hG : MeasurableSet G :=
    measurableSet_le (measurable_id.sub hY).abs measurable_const
  have hbad : lam Gᶜ ≤ ENNReal.ofReal r := by
    rw [measure_compl hG (measure_ne_top _ _), measure_univ]
    calc
      1 - lam G ≤ 1 - ENNReal.ofReal (1 - r) := tsub_le_tsub_left hb _
      _ = ENNReal.ofReal r := by
        rw [ENNReal.ofReal_sub 1 hr, ENNReal.ofReal_one]
        exact ENNReal.sub_sub_cancel ENNReal.one_ne_top
          (by simpa using ENNReal.ofReal_le_ofReal hr1)
  refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
  unfold kyFan
  apply csInf_le ⟨0, fun _ hl => hl.1.le⟩
  refine ⟨hr.trans_lt he, ?_⟩
  calc
    lam {x | e ≤ |id x - Y x|} ≤ lam Gᶜ := by
      apply measure_mono
      intro x hx
      change e ≤ |x - Y x| at hx
      show ¬ |x - Y x| ≤ r
      exact not_le_of_gt (he.trans_le hx)
    _ ≤ ENNReal.ofReal r := hbad
    _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal he.le

end KyFan35695

open MeasureTheory Set OMA.S_mo_35695 KyFan35695

theorem OMA.solution : type_of% @OMA.S_mo_35695.main := by
  intro μ hμ
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨Z, hZ, hZmap, _⟩ := finiteQuantile μ inferInstance
  have hex : ∃ Z, Measurable Z ∧ lam.map Z = μ := by
    refine ⟨Z, hZ, ?_⟩
    simpa [lam, measureReal_def] using hZmap
  obtain ⟨r, γ, hr₀, hr₁, hprob, hf, hs, hmass, hmin⟩ := optimalCoupling μ hex
  let _ : IsProbabilityMeasure γ := hprob
  have hrounded : ∃ Y : ℝ → ℝ, Measurable Y ∧ lam.map Y = μ ∧
      ENNReal.ofReal (1 - r) ≤ lam {x | |x - Y x| ≤ r} := by
    rcases hr₀.eq_or_lt with hr | hr
    · subst r
      have hc : γ.map Prod.fst = γ.map Prod.snd :=
        law_eq_of_diagonal γ (by simpa using hmass)
      refine ⟨id, measurable_id, ?_, ?_⟩
      · rw [Measure.map_id, ← hf, hc, hs]
      · simp [lam, Real.volume_Ioo]
    · obtain ⟨Y, hY, hYmap, hYmass⟩ := roundCoupling γ hf r hr
        (fun a b ha hab hb hlen ↦ roundBlock finiteQuantile γ hf ha hab hb hlen)
      exact ⟨Y, hY, hYmap.trans hs, hmass.trans hYmass⟩
  obtain ⟨Y, hY, hYmap, hYmass⟩ := hrounded
  exact ⟨Y, hY, hYmap, fun W hW hWmap ↦
    (kyFan_le_of_good Y hY r hr₀ hr₁ hYmass).trans (hmin W hW hWmap)⟩
