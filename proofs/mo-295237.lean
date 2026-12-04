import OMAStatements.S_mo_295237

/-!
A measurable atom enumeration comes from rational quantiles. The masses at
first occurrences give normalized stick fractions. For the independent-location
criterion, sample from the weight indices first and then assign the atom marks.
The strong law recovers the random measure law from its finite sample laws.
-/

open Filter MeasureTheory Set Function
open scoped BigOperators Topology ENNReal

namespace OMA.S_mo_295237

private theorem atomic_fromWeights {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (w : ℕ → ℝ≥0∞) (x : ℕ → E) :
    PurelyAtomic (fromWeights w x) := by
  refine ⟨Set.range x, Set.countable_range x, ?_⟩
  rw [fromWeights, Measure.sum_apply_eq_zero]
  intro j
  rw [Measure.smul_apply, Measure.dirac_apply]
  simp [Set.indicator_of_notMem]

private theorem measurable_fromWeights {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {w : ℕ → Ω → ℝ≥0∞} {x : ℕ → Ω → E}
    (hw : ∀ j, Measurable (w j)) (hx : ∀ j, Measurable (x j)) :
    Measurable (fun ω => fromWeights (fun j => w j ω) (fun j => x j ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [fromWeights, Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul]
  exact Measurable.tsum (fun j =>
    (hw j).mul ((Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp (hx j))))

private noncomputable def tailMass (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑' j : ℕ, w (j + n)

private noncomputable def breakOfWeights (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  w n / tailMass w n

private theorem tailMass_succ (w : ℕ → ℝ≥0∞) (n : ℕ) :
    tailMass w n = w n + tailMass w (n + 1) := by
  unfold tailMass
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp [Nat.add_assoc, Nat.add_comm n 1]

private theorem measurable_breakOfWeights {Ω : Type*} [MeasurableSpace Ω]
    {w : ℕ → Ω → ℝ≥0∞} (hw : ∀ j, Measurable (w j)) (n : ℕ) :
    Measurable (fun ω => breakOfWeights (fun j => w j ω) n) := by
  exact (hw n).div (Measurable.tsum (fun j => hw (j + n)))

private theorem weights_to_breaks (w : ℕ → ℝ≥0∞) (hw : (∑' j, w j) = 1) :
    (∀ n, breakOfWeights w n ≤ 1) ∧
    (∀ n, remaining (breakOfWeights w) n = tailMass w n) ∧
    (∀ n, breakOfWeights w n * remaining (breakOfWeights w) n = w n) ∧
    Tendsto (remaining (breakOfWeights w)) atTop (𝓝 0) := by
  have htail : ∀ n, tailMass w n ≤ 1 := by
    intro n
    induction n with
    | zero => simp [tailMass, hw]
    | succ n ih =>
      rw [tailMass_succ w n] at ih
      exact (le_add_self).trans ih
  have hfin (n : ℕ) : tailMass w n ≠ ∞ :=
    ne_of_lt ((htail n).trans_lt ENNReal.one_lt_top)
  have hweight (n : ℕ) : w n ≤ tailMass w n := by
    rw [tailMass_succ]
    exact le_self_add
  have hbreak (n : ℕ) : breakOfWeights w n ≤ 1 := by
    unfold breakOfWeights
    exact ENNReal.div_le_of_le_mul (by simpa using hweight n)
  have hrecover (n : ℕ) : breakOfWeights w n * tailMass w n = w n := by
    exact ENNReal.div_mul_cancel' (fun h => le_antisymm (h ▸ hweight n) bot_le)
      (fun h => (hfin n h).elim)
  have hremaining (n : ℕ) : remaining (breakOfWeights w) n = tailMass w n := by
    induction n with
    | zero => simp [remaining, tailMass, hw]
    | succ n ih =>
      unfold remaining at *
      rw [Finset.prod_range_succ, ih, ENNReal.mul_sub (fun _ _ => hfin n),
        mul_one, mul_comm _ (breakOfWeights w n), hrecover]
      exact ENNReal.sub_eq_of_eq_add_rev' (hfin n) (tailMass_succ w n)
  refine ⟨hbreak, hremaining, fun n => ?_, ?_⟩
  · rw [hremaining, hrecover]
  · rw [show remaining (breakOfWeights w) = tailMass w from funext hremaining]
    exact ENNReal.tendsto_sum_nat_add w (by simp [hw])

private theorem atomic_of_breaks_ae {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] (P : Measure Ω)
    (M : Ω → Measure E) (breaks : ℕ → Ω → ℝ≥0∞) (x : ℕ → Ω → E)
    (h : ∀ᵐ ω ∂P, M ω = fromBreaks (fun j => breaks j ω) (fun j => x j ω)) :
    ∀ᵐ ω ∂P, PurelyAtomic (M ω) := by
  filter_upwards [h] with ω hω
  rw [hω]
  exact atomic_fromWeights
    (fun j => breaks j ω * remaining (fun k => breaks k ω) j) (fun j => x j ω)


section AtomQuantile

open unitInterval

private noncomputable def atomQuantile (μ : Measure I) (t : I) : I :=
  sSup {x | μ.real (Iic x) < (t : ℝ)}

-- The measurable quantile construction follows Mathlib's
-- Probability.Kernel.Representation (Gaëtan Serré and Rémy Degenne, Apache 2.0).
private theorem measurable_atomQuantile {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure I} (hM : Measurable M) (hfinite : ∀ ω, IsFiniteMeasure (M ω)) (t : I) :
    Measurable (fun ω => atomQuantile (M ω) t) := by
  refine measurable_of_Ioi fun a => ?_
  have heq : (fun ω => atomQuantile (M ω) t) ⁻¹' Ioi a =
      ⋃ (q : ℚ) (hq : (q : ℝ) ∈ I) (_ : (a : ℝ) < q),
        {ω | (M ω).real (Iic ⟨q, hq⟩) < (t : ℝ)} := by
    ext ω
    simp only [mem_preimage, mem_Ioi, atomQuantile, lt_sSup_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hay⟩
      obtain ⟨q, haq, hqy⟩ := exists_rat_btwn (show (a : ℝ) < (y : ℝ) from hay)
      have hq : (q : ℝ) ∈ I := ⟨a.2.1.trans haq.le, hqy.le.trans y.2.2⟩
      refine ⟨q, hq, haq, ?_⟩
      have := hfinite ω
      exact (measureReal_mono (Iic_subset_Iic.2 (show (⟨q, hq⟩ : I) ≤ y from hqy.le))).trans_lt hy
    · rintro ⟨q, hq, haq, h⟩
      exact ⟨⟨q, hq⟩, h, haq⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq =>
    MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt ((Measure.measurable_coe measurableSet_Iic).comp hM).ennreal_toReal
    measurable_const

private theorem atomQuantile_eq {μ : Measure I} [IsFiniteMeasure μ] {t y : I}
    (hleft : μ.real (Iio y) < (t : ℝ)) (hright : (t : ℝ) < μ.real (Iic y)) :
    atomQuantile μ t = y := by
  apply sSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro z hz
    by_contra! h
    exact (not_lt_of_ge
      (hright.le.trans (measureReal_mono (Iic_subset_Iic.2 h.le)))) hz
  · intro z hz
    obtain ⟨a, hza, hay⟩ := exists_between hz
    refine ⟨a, ?_, hza⟩
    exact (measureReal_mono (fun x hx => lt_of_le_of_lt hx hay)).trans_lt hleft

private theorem has_rational_quantile {μ : Measure I} [IsProbabilityMeasure μ] {y : I}
    (hy : μ {y} ≠ 0) :
    ∃ (q : ℚ) (hq : (q : ℝ) ∈ I), atomQuantile μ ⟨q, hq⟩ = y := by
  have hsplit : Iic y = Iio y ∪ {y} := by
    ext z
    simp only [mem_Iic, mem_union, mem_Iio, mem_singleton_iff]
    exact le_iff_lt_or_eq
  have hdisj : Disjoint (Iio y) ({y} : Set I) := by
    simp
  have hpos : 0 < μ.real {y} := ENNReal.toReal_pos hy (measure_ne_top μ _)
  have hmass : μ.real (Iio y) < μ.real (Iic y) := by
    rw [hsplit, measureReal_union hdisj (measurableSet_singleton y)]
    exact lt_add_of_pos_right _ hpos
  obtain ⟨q, hleft, hright⟩ := exists_rat_btwn hmass
  have hq : (q : ℝ) ∈ I :=
    ⟨measureReal_nonneg.trans hleft.le, hright.le.trans measureReal_le_one⟩
  exact ⟨q, hq, atomQuantile_eq hleft hright⟩

private theorem measurable_atom_enumeration {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (M : Ω → Measure E) (hM : Measurable M) (hprob : ∀ ω, M ω Set.univ = 1) :
    ∃ x : ℕ → Ω → E, (∀ j, Measurable (x j)) ∧
      ∀ ω y, M ω {y} ≠ 0 → ∃ j, x j ω = y := by
  classical
  let g := sigmoid ∘ embeddingReal E
  have hg := measurableEmbedding_sigmoid_comp_embeddingReal E
  let N := fun ω => (M ω).map g
  have hNfin (ω : Ω) : IsFiniteMeasure (N ω) := by
    have : IsProbabilityMeasure (M ω) := ⟨hprob ω⟩
    have : IsProbabilityMeasure (N ω) := Measure.isProbabilityMeasure_map hg.measurable.aemeasurable
    infer_instance
  have hN : Measurable N := (Measure.measurable_map g hg.measurable).comp hM
  let : Nonempty {q : ℚ // (q : ℝ) ∈ I} := ⟨⟨0, by simp⟩⟩
  obtain ⟨enumerate, hsurj⟩ := exists_surjective_nat {q : ℚ // (q : ℝ) ∈ I}
  let toUnit : {q : ℚ // (q : ℝ) ∈ I} → I := fun q => ⟨q.1, q.2⟩
  refine ⟨fun j ω => hg.invFun (atomQuantile (N ω) (toUnit (enumerate j))),
    fun j => hg.measurable_invFun.comp (measurable_atomQuantile hN hNfin _), ?_⟩
  intro ω y hy
  have : IsProbabilityMeasure (M ω) := ⟨hprob ω⟩
  have : IsProbabilityMeasure (N ω) := Measure.isProbabilityMeasure_map hg.measurable.aemeasurable
  have heq : N ω {g y} = M ω {y} := by
    rw [hg.map_apply]
    congr 1
    ext x
    change g x = g y ↔ x = y
    exact hg.injective.eq_iff
  obtain ⟨q, hq, hquantile⟩ := has_rational_quantile (heq.symm ▸ hy)
  obtain ⟨j, hj⟩ := hsurj ⟨q, hq⟩
  refine ⟨j, ?_⟩
  change hg.invFun (atomQuantile (N ω) (toUnit (enumerate j))) = y
  rw [hj]
  change hg.invFun (atomQuantile (N ω) ⟨q, hq⟩) = y
  rw [hquantile]
  exact hg.leftInverse_invFun y

end AtomQuantile

private theorem measurable_singleton_mass {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E]
    {M : Ω → Measure E} (hM : Measurable M) (hprob : ∀ ω, M ω Set.univ = 1)
    {x : Ω → E} (hx : Measurable x) :
    Measurable (fun ω => M ω {x ω}) := by
  let κ : ProbabilityTheory.Kernel Ω E := ⟨M, hM⟩
  have hκ (ω : Ω) : IsFiniteMeasure (κ ω) := by
    exact ⟨by change M ω Set.univ < ∞; rw [hprob]; exact ENNReal.one_lt_top⟩
  have hdiag : MeasurableSet {p : Ω × E | x p.1 = p.2} :=
    measurableSet_eq_fun (hx.comp measurable_fst) measurable_snd
  convert ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite hdiag hκ using 1
  funext ω
  congr 1
  ext y
  simp [eq_comm]

private theorem null_compl_range_of_atomic {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {μ : Measure E} (h : PurelyAtomic μ) {x : ℕ → E}
    (hx : ∀ y, μ {y} ≠ 0 → ∃ j, x j = y) :
    μ (range x)ᶜ = 0 := by
  rcases h with ⟨s, hs, hsnull⟩
  have hmissing : μ (s \ range x) = 0 := by
    let : Countable ↥(s \ range x) := (hs.mono sdiff_subset).to_subtype
    have heq : (⋃ y : ↥(s \ range x), ({(y : E)} : Set E)) = s \ range x := by
      ext z
      simp
    rw [← heq]
    apply measure_iUnion_null
    intro y
    by_contra! hy
    obtain ⟨j, hj⟩ := hx y hy
    exact y.2.2 ⟨j, hj⟩
  refine measure_mono_null (t := sᶜ ∪ (s \ range x)) ?_ (measure_union_null hsnull hmissing)
  intro y hy
  by_cases hys : y ∈ s
  · exact Or.inr ⟨hys, hy⟩
  · exact Or.inl hys

private noncomputable def firstMass {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (x : ℕ → E) (j : ℕ) : ℝ≥0∞ :=
  by
    classical
    exact if ∀ i : Fin j, x i ≠ x j then μ {x j} else 0

private theorem measurable_firstMass {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E]
    {M : Ω → Measure E} (hM : Measurable M) (hprob : ∀ ω, M ω Set.univ = 1)
    {x : ℕ → Ω → E} (hx : ∀ n, Measurable (x n)) (j : ℕ) :
    Measurable (fun ω => firstMass (M ω) (fun i => x i ω) j) := by
  classical
  have hfirst : MeasurableSet {ω | ∀ i : Fin j, x i ω ≠ x j ω} := by
    rw [show {ω | ∀ i : Fin j, x i ω ≠ x j ω} = ⋂ i : Fin j, {ω | x i ω ≠ x j ω}
      from by ext ω; simp]
    exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (hx i) (hx j)).compl
  exact Measurable.ite hfirst (measurable_singleton_mass hM hprob (hx j)) measurable_const

private theorem fromWeights_firstMass {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {μ : Measure E} (x : ℕ → E)
    (hsupport : μ (range x)ᶜ = 0) :
    fromWeights (firstMass μ x) x = μ := by
  classical
  let first := fun j : ℕ => ∀ i : Fin j, x i ≠ x j
  let cell := fun j => if first j then ({x j} : Set E) else ∅
  have hmeas (j : ℕ) : MeasurableSet (cell j) := by
    unfold cell
    split
    · exact measurableSet_singleton _
    · exact MeasurableSet.empty
  have hpair : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
    have ordered (i j : ℕ) (hij : i < j) : Disjoint (cell i) (cell j) := by
      by_cases h : first j
      · have hne : x i ≠ x j := h ⟨i, hij⟩
        by_cases hi : first i <;> simp [cell, h, hi, hne]
      · simp [cell, h]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered _ _ h
    · exact (ordered _ _ h).symm
  have hu : (⋃ j, cell j) = range x := by
    ext y
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      by_cases h : first j
      · change y ∈ (if first j then ({x j} : Set E) else ∅) at hj
        rw [if_pos h, mem_singleton_iff] at hj
        exact hj.symm
      · simp [cell, h] at hj
    · intro h
      let j := Nat.find h
      have hj : x j = y := Nat.find_spec h
      have hfirst : first j := by
        intro i heq
        exact Nat.find_min h i.isLt (heq.trans hj)
      exact ⟨j, by simp [cell, hfirst, hj]⟩
  ext S hS
  rw [fromWeights, Measure.sum_apply _ hS]
  have hrestrict : μ (range x ∩ S) = μ S :=
    measure_eq_measure_of_null_sdiff inter_subset_right
      (measure_mono_null (by intro y hy; exact fun hyr => hy.2 ⟨hyr, hy.1⟩) hsupport)
  rw [← hrestrict, ← hu, iUnion_inter,
    measure_iUnion (fun i j hij => (hpair hij).mono inter_subset_left inter_subset_left)
      (fun j => (hmeas j).inter hS)]
  apply tsum_congr
  intro j
  change (((if first j then μ {x j} else 0) • Measure.dirac (x j)) S) =
    μ ((if first j then ({x j} : Set E) else ∅) ∩ S)
  by_cases h : first j
  · rw [if_pos h, if_pos h, Measure.smul_apply, smul_eq_mul]
    by_cases hj : x j ∈ S
    · rw [Measure.dirac_apply_of_mem hj, mul_one, inter_eq_left.2 (singleton_subset_iff.2 hj)]
    · have hcell : ({x j} : Set E) ∩ S = ∅ := by
        ext y
        simp +contextual [hj]
      rw [hcell, measure_empty, Measure.dirac_apply, indicator_of_notMem hj, mul_zero]
  · simp only [if_neg h, zero_smul, Measure.coe_zero, Pi.zero_apply, empty_inter, measure_empty]

private theorem atomic_iff_stickBreaking {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) (M : Ω → Measure E) (hM : Measurable M)
    (hprob : ∀ ω, M ω Set.univ = 1) :
    (∀ᵐ ω ∂P, PurelyAtomic (M ω)) ↔
      ∃ (breaks : ℕ → Ω → ℝ≥0∞) (atom : ℕ → Ω → E),
        (∀ n, Measurable (breaks n) ∧ Measurable (atom n)) ∧
        ∀ᵐ ω ∂P,
          (∀ n, breaks n ω ≤ 1) ∧
          Tendsto (remaining (fun n => breaks n ω)) atTop (𝓝 0) ∧
          M ω = fromBreaks (fun n => breaks n ω) (fun n => atom n ω) := by
  constructor
  · intro hatomic
    obtain ⟨x, hx, hcover⟩ := measurable_atom_enumeration M hM hprob
    let w := fun j ω => firstMass (M ω) (fun i => x i ω) j
    have hw (j : ℕ) : Measurable (w j) := measurable_firstMass hM hprob hx j
    refine ⟨fun j ω => breakOfWeights (fun i => w i ω) j, x,
      fun j => ⟨measurable_breakOfWeights hw j, hx j⟩, ?_⟩
    filter_upwards [hatomic] with ω hω
    have hrebuild : fromWeights (fun j => w j ω) (fun j => x j ω) = M ω :=
      fromWeights_firstMass _ (null_compl_range_of_atomic hω (hcover ω))
    have hnormalized : (∑' j, w j ω) = 1 := by
      simpa [fromWeights, Measure.sum_apply _ MeasurableSet.univ] using
        (congrArg (fun ν : Measure E => ν Set.univ) hrebuild).trans (hprob ω)
    obtain ⟨hbound, -, hrecover, hzero⟩ := weights_to_breaks (fun j => w j ω) hnormalized
    refine ⟨hbound, hzero, ?_⟩
    unfold fromBreaks
    simp_rw [hrecover]
    exact hrebuild.symm
  · rintro ⟨breaks, x, -, h⟩
    exact atomic_of_breaks_ae P M breaks x (h.mono fun _ hω => hω.2.2)

private theorem firstIndex_hits {E : Type*} {n : ℕ} (x : Fin n → E) (i : Fin n) :
    x (firstIndex x i) = x i := by
  classical
  let candidates := Finset.univ.filter (fun j : Fin n => x j = x i)
  have hi : i ∈ candidates := by simp [candidates]
  have hmin : firstIndex x i ∈ candidates := Finset.min'_mem candidates ⟨i, hi⟩
  exact (Finset.mem_filter.mp hmin).2

private theorem firstIndex_le_of_eq {E : Type*} {n : ℕ} (x : Fin n → E) (i j : Fin n)
    (h : x j = x i) : firstIndex x i ≤ j := by
  classical
  let candidates := Finset.univ.filter (fun j : Fin n => x j = x i)
  have hj : j ∈ candidates := by simp [candidates, h]
  exact Finset.min'_le candidates j hj

private theorem firstIndex_congr_equalities {E F : Type*} {n : ℕ}
    {x : Fin n → E} {y : Fin n → F}
    (h : ∀ i j, x i = x j ↔ y i = y j) :
    firstIndex x = firstIndex y := by
  funext i
  exact le_antisymm
    (firstIndex_le_of_eq _ _ _ ((h _ _).2 (firstIndex_hits _ _)))
    (firstIndex_le_of_eq _ _ _ ((h _ _).1 (firstIndex_hits _ _)))

private theorem firstIndex_eq_iff {E : Type*} {n : ℕ} (x : Fin n → E) (r : Fin n → Fin n) :
    firstIndex x = r ↔ ∀ i, x (r i) = x i ∧ ∀ j, j < r i → x j ≠ x i := by
  constructor
  · rintro rfl i
    exact ⟨firstIndex_hits x i, fun j hlt heq =>
      (not_lt_of_ge (firstIndex_le_of_eq _ _ _ heq)) hlt⟩
  · intro h
    funext i
    refine le_antisymm (firstIndex_le_of_eq _ _ _ (h i).1) ?_
    exact le_of_not_gt fun hlt => (h i).2 _ hlt (firstIndex_hits _ _)

private theorem measurable_firstIndex {E : Type*} [MeasurableSpace E] [MeasurableEq E] (n : ℕ) :
    Measurable (firstIndex : (Fin n → E) → (Fin n → Fin n)) := by
  classical
  apply measurable_to_countable'
  intro r
  rw [show firstIndex ⁻¹' {r} =
    ⋂ i : Fin n, ({x : Fin n → E | x (r i) = x i} ∩
      ⋂ j : Fin n, ⋂ (_ : j < r i), {x : Fin n → E | x j ≠ x i}) from by
        ext x
        simp [firstIndex_eq_iff]]
  refine MeasurableSet.iInter fun i => (measurableSet_eq_fun
    (measurable_pi_apply (r i)) (measurable_pi_apply i)).inter ?_
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).compl

private theorem firstIndex_marked_injective {E : Type*} {n : ℕ}
    (indices : Fin n → ℕ) {loc : ℕ → E} (hinj : Injective loc) :
    firstIndex (fun i => loc (indices i)) = firstIndex indices :=
  firstIndex_congr_equalities fun _ _ => hinj.eq_iff

private theorem firstIndex_same_block_iff {E : Type*} {n : ℕ} (x : Fin n → E) (i j : Fin n) :
    firstIndex x i = firstIndex x j ↔ x i = x j := by
  constructor
  · intro h
    rw [← firstIndex_hits x i, ← firstIndex_hits x j, h]
  · intro h
    exact le_antisymm
      (firstIndex_le_of_eq _ _ _ ((firstIndex_hits x j).trans h.symm))
      (firstIndex_le_of_eq _ _ _ ((firstIndex_hits x i).trans h))

private theorem measurable_iidSamples {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (M : Ω → Measure E) (hM : Measurable M) (hprob : ∀ ω, M ω univ = 1) (n : ℕ) :
    Measurable (fun ω => iidSamples (M ω) n) := by
  have hP (ω : Ω) : IsProbabilityMeasure (M ω) := ⟨hprob ω⟩
  have (ω : Ω) : IsProbabilityMeasure (iidSamples (M ω) n) := by
    have := hP ω
    exact Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => M ω)
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨S, hS, rfl⟩
  have heval (ω : Ω) : iidSamples (M ω) n (univ.pi S) = ∏ i, M ω (S i) := by
    have := hP ω
    exact Measure.pi_pi _ _
  simp_rw [heval]
  exact Finset.measurable_fun_prod _ fun i _ => (Measure.measurable_coe (hS i (mem_univ i))).comp hM

private theorem iid_locations_injective_ae {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    (H : Measure E) [IsProbabilityMeasure H] (hH : ∀ x, H {x} = 0) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => H), Injective x := by
  let L := Measure.infinitePi fun _ : ℕ => H
  change ∀ᵐ x ∂L, ∀ i j : ℕ, x i = x j → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  · simp only [hij, imp_false, ae_iff, not_not]
    let f := fun x : ℕ → E => (x i, x j)
    have hf : Measurable f := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    change L (f ⁻¹' diagonal E) = 0
    rw [← Measure.map_apply hf measurableSet_diagonal, Measure.infinitePi_map_eval_prod hij,
      Measure.prod_apply measurableSet_diagonal]
    have hsection (x : E) : Prod.mk x ⁻¹' diagonal E = {x} := by
      ext y
      simp [eq_comm]
    simp [hsection, hH]

private noncomputable def infiniteSamples {E : Type*} [MeasurableSpace E]
    (μ : Measure E) : Measure (ℕ → E) :=
  Measure.infinitePi fun _ : ℕ => μ

private theorem infiniteSamples_cylinder {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (I : Finset ℕ) (A : Set (I → E))
    (hA : MeasurableSet A) :
    infiniteSamples μ (cylinder I A) = iidSamples μ (Fintype.card I)
      ((MeasurableEquiv.piCongrLeft (fun _ : I => E) (Fintype.equivFin I).symm) ⁻¹' A) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : I => E) (Fintype.equivFin I).symm
  have hmap : (iidSamples μ (Fintype.card I)).map e = Measure.pi (fun _ : I => μ) :=
    Measure.pi_map_piCongrLeft (Fintype.equivFin I).symm (fun _ => μ)
  rw [infiniteSamples, cylinder, ← Measure.map_apply (Finset.measurable_restrict I) hA,
    Measure.infinitePi_map_restrict, ← hmap, Measure.map_apply e.measurable hA]

private theorem measurable_infiniteSamples {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (M : Ω → Measure E) (hM : Measurable M) (hprob : ∀ ω, M ω univ = 1) :
    Measurable (fun ω => infiniteSamples (M ω)) := by
  classical
  have hP (ω : Ω) : IsProbabilityMeasure (M ω) := ⟨hprob ω⟩
  have (ω : Ω) : IsProbabilityMeasure (infiniteSamples (M ω)) := by
    have := hP ω
    unfold infiniteSamples
    infer_instance
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro S hS
  obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders S).mp hS
  let e := MeasurableEquiv.piCongrLeft (fun _ : I => E) (Fintype.equivFin I).symm
  have heval (ω : Ω) : infiniteSamples (M ω) (cylinder I A) =
      iidSamples (M ω) (Fintype.card I) (e ⁻¹' A) := by
    have := hP ω
    exact infiniteSamples_cylinder (M ω) I A hA
  simp_rw [heval]
  exact (Measure.measurable_coe (e.measurable hA)).comp (measurable_iidSamples M hM hprob _)

private theorem finite_samples_determine_infinite_mixture {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (M : Ω → Measure E) (N : Ω' → Measure E) (hM : Measurable M) (hN : Measurable N)
    (hprobM : ∀ ω, M ω univ = 1) (hprobN : ∀ ω, N ω univ = 1)
    (h : ∀ (n : ℕ) (S : Set (Fin n → E)), MeasurableSet S →
      (∫⁻ ω, iidSamples (M ω) n S ∂P) = ∫⁻ ω, iidSamples (N ω) n S ∂Q) :
    P.bind (fun ω => infiniteSamples (M ω)) = Q.bind (fun ω => infiniteSamples (N ω)) := by
  classical
  have hPm := (measurable_infiniteSamples M hM hprobM).aemeasurable (μ := P)
  have hQm := (measurable_infiniteSamples N hN hprobN).aemeasurable (μ := Q)
  have hPprob : IsProbabilityMeasure (P.bind (fun ω => infiniteSamples (M ω))) := by
    refine isProbabilityMeasure_bind hPm (Filter.Eventually.of_forall fun ω => ?_)
    have : IsProbabilityMeasure (M ω) := ⟨hprobM ω⟩
    unfold infiniteSamples
    infer_instance
  have hQprob : IsProbabilityMeasure (Q.bind (fun ω => infiniteSamples (N ω))) := by
    refine isProbabilityMeasure_bind hQm (Filter.Eventually.of_forall fun ω => ?_)
    have : IsProbabilityMeasure (N ω) := ⟨hprobN ω⟩
    unfold infiniteSamples
    infer_instance
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun S hS => ?_) (by simp)
  obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders S).mp hS
  rw [Measure.bind_apply hA.cylinder hPm, Measure.bind_apply hA.cylinder hQm]
  let e := MeasurableEquiv.piCongrLeft (fun _ : I => E) (Fintype.equivFin I).symm
  have heval (μ : Measure E) [IsProbabilityMeasure μ] :
      infiniteSamples μ (cylinder I A) = iidSamples μ (Fintype.card I) (e ⁻¹' A) := by
    exact infiniteSamples_cylinder μ I A hA
  calc
    _ = ∫⁻ ω, iidSamples (M ω) (Fintype.card I) (e ⁻¹' A) ∂P := by
      apply lintegral_congr
      intro ω
      have : IsProbabilityMeasure (M ω) := ⟨hprobM ω⟩
      exact heval _
    _ = ∫⁻ ω, iidSamples (N ω) (Fintype.card I) (e ⁻¹' A) ∂Q :=
      h _ _ (e.measurable hA)
    _ = _ := by
      apply lintegral_congr
      intro ω
      have : IsProbabilityMeasure (N ω) := ⟨hprobN ω⟩
      exact (heval _).symm

open ProbabilityTheory

private noncomputable def empiricalAverage {E : Type*} (A : Set E) (x : ℕ → E) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, A.indicator (fun _ => (1 : ℝ)) (x i)) / (n : ℝ)

private noncomputable def empiricalMass {E : Type*} (A : Set E) (x : ℕ → E) : ℝ≥0∞ :=
  atTop.limsup (fun n => ENNReal.ofReal (empiricalAverage A x n))

private theorem measurable_empiricalMass {E : Type*} [MeasurableSpace E] {A : Set E}
    (hA : MeasurableSet A) : Measurable (empiricalMass A) := by
  apply Measurable.limsup
  intro n
  apply Measurable.ennreal_ofReal
  exact (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hA).comp (measurable_pi_apply i)).div_const _

private theorem empiricalMass_ae_eq {E : Type*} [MeasurableSpace E] {A : Set E}
    (hA : MeasurableSet A) (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂infiniteSamples μ, empiricalMass A x = μ A := by
  classical
  let g := A.indicator (fun _ : E => (1 : ℝ))
  let X := fun i (x : ℕ → E) => g (x i)
  have hg : Measurable g := measurable_const.indicator hA
  have hm (i : ℕ) : Measurable (X i) := hg.comp (measurable_pi_apply i)
  have hp (i : ℕ) : MeasurePreserving (fun x : ℕ → E => x i) (infiniteSamples μ) μ :=
    measurePreserving_eval_infinitePi (fun _ => μ) i
  have hintg : Integrable g μ := (integrable_const _).indicator hA
  have hint : Integrable (X 0) (infiniteSamples μ) := by
    have hmap : Integrable g ((infiniteSamples μ).map (fun x : ℕ → E => x 0)) := by
      rw [(hp 0).map_eq]
      exact hintg
    exact hmap.comp_measurable (hp 0).measurable
  have hindep : iIndepFun X (infiniteSamples μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (fun _ => hg)
  have hlaw (i : ℕ) : (infiniteSamples μ).map (X i) = μ.map g := by
    change (infiniteSamples μ).map (g ∘ fun x : ℕ → E => x i) = μ.map g
    rw [← Measure.map_map hg (hp i).measurable, (hp i).map_eq]
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) (infiniteSamples μ) (infiniteSamples μ) :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hlaw i).trans (hlaw 0).symm⟩
  have hmean : (∫ x, X 0 x ∂infiniteSamples μ) = μ.real A := by
    change (∫ x, g (x 0) ∂infiniteSamples μ) = μ.real A
    rw [← integral_map (hp 0).measurable.aemeasurable hg.aestronglyMeasurable, (hp 0).map_eq]
    simp [g, integral_indicator hA]
  have hlimit := strong_law_ae_real X hint (fun _ _ hij => hindep.indepFun hij) hident
  rw [hmean] at hlimit
  filter_upwards [hlimit] with x hx
  have ht : Tendsto (fun n => ENNReal.ofReal (empiricalAverage A x n)) atTop
      (𝓝 (ENNReal.ofReal (μ.real A))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
  exact ht.limsup_eq.trans (ofReal_measureReal (measure_ne_top μ _))

private theorem recover_finite_evaluation_law {Ω E J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [Countable J]
    (P : Measure Ω) (M : Ω → Measure E) (hM : Measurable M)
    (hprob : ∀ ω, M ω univ = 1) (A : J → Set E) (hA : ∀ j, MeasurableSet (A j)) :
    (P.bind (fun ω => infiniteSamples (M ω))).map (fun x j => empiricalMass (A j) x) =
      P.map (fun ω j => M ω (A j)) := by
  let recover := fun (x : ℕ → E) (j : J) => empiricalMass (A j) x
  let evaluate := fun (ω : Ω) (j : J) => M ω (A j)
  have hrecover : Measurable recover := measurable_pi_iff.2
    fun j => measurable_empiricalMass (hA j)
  have hevaluate : Measurable evaluate := measurable_pi_iff.2
    fun j => (Measure.measurable_coe (hA j)).comp hM
  have hinf := measurable_infiniteSamples M hM hprob
  change (P.bind (fun ω => infiniteSamples (M ω))).map recover = P.map evaluate
  rw [← Measure.bind_dirac_eq_map P hevaluate]
  ext B hB
  have hdirac : Measurable (fun x => Measure.dirac (evaluate x)) :=
    Measure.measurable_dirac.comp hevaluate
  rw [Measure.map_apply hrecover hB, Measure.bind_apply (hrecover hB) hinf.aemeasurable,
    Measure.bind_apply hB hdirac.aemeasurable]
  apply lintegral_congr
  intro ω
  have : IsProbabilityMeasure (M ω) := ⟨hprob ω⟩
  have : IsProbabilityMeasure (infiniteSamples (M ω)) := by
    unfold infiniteSamples
    infer_instance
  have hae : recover =ᵐ[infiniteSamples (M ω)] fun _ => evaluate ω := by
    have hf : ∀ᵐ x ∂infiniteSamples (M ω), ∀ j, recover x j = evaluate ω j := by
      rw [ae_all_iff]
      intro j
      exact empiricalMass_ae_eq (hA j) (M ω)
    exact hf.mono fun _ hp => funext hp
  rw [← Measure.map_apply hrecover hB, Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

private theorem measure_law_eq_of_infinite_sample_mixture {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (M : Ω → Measure E) (N : Ω' → Measure E) (hM : Measurable M) (hN : Measurable N)
    (hprobM : ∀ ω, M ω univ = 1) (hprobN : ∀ ω, N ω univ = 1)
    (hmix : P.bind (fun ω => infiniteSamples (M ω)) = Q.bind (fun ω => infiniteSamples (N ω))) :
    P.map M = Q.map N := by
  classical
  let S := {A : Set E // MeasurableSet A}
  let evaluate := fun (μ : Measure E) (A : S) => μ A.1
  have heval : Measurable evaluate := measurable_pi_iff.2 fun A => Measure.measurable_coe A.2
  have hcomap : MeasurableSpace.comap evaluate (MeasurableSpace.pi (X := fun _ : S => ℝ≥0∞)) =
      (inferInstance : MeasurableSpace (Measure E)) := by
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    change (⨆ s : S, (borel ℝ≥0∞).comap (fun μ : Measure E => μ s.1)) =
      ⨆ (s : Set E) (_ : MeasurableSet s), (borel ℝ≥0∞).comap (fun μ : Measure E => μ s)
    exact iSup_subtype'' {s : Set E | MeasurableSet s}
      (fun s => (borel ℝ≥0∞).comap (fun μ : Measure E => μ s))
  have hPM : IsProbabilityMeasure (P.map (evaluate ∘ M)) :=
    Measure.isProbabilityMeasure_map (heval.comp hM).aemeasurable
  have hQN : IsProbabilityMeasure (Q.map (evaluate ∘ N)) :=
    Measure.isProbabilityMeasure_map (heval.comp hN).aemeasurable
  have hall : P.map (evaluate ∘ M) = Q.map (evaluate ∘ N) := by
    refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (fun T hT => ?_) (by simp)
    obtain ⟨I, B, hB, rfl⟩ := (mem_measurableCylinders T).mp hT
    have hI := Finset.measurable_restrict (X := fun _ : S => ℝ≥0∞) I
    rw [cylinder, ← Measure.map_apply hI hB, ← Measure.map_apply hI hB,
      Measure.map_map hI (heval.comp hM), Measure.map_map hI (heval.comp hN)]
    have hP := recover_finite_evaluation_law P M hM hprobM (fun A : I => A.1.1)
      (fun A => A.1.2)
    have hQ := recover_finite_evaluation_law Q N hN hprobN (fun A : I => A.1.1)
      (fun A => A.1.2)
    change (P.map (fun ω (A : I) => M ω A.1.1)) B =
      (Q.map (fun ω (A : I) => N ω A.1.1)) B
    rw [← hP, ← hQ, hmix]
  have hall' : (P.map M).map evaluate = (Q.map N).map evaluate := by
    rw [Measure.map_map heval hM, Measure.map_map heval hN]
    exact hall
  ext T hT
  have hT' : @MeasurableSet (Measure E) (MeasurableSpace.comap evaluate
      (MeasurableSpace.pi (X := fun _ : S => ℝ≥0∞))) T := hcomap.symm ▸ hT
  obtain ⟨B, hB, rfl⟩ := hT'
  rw [← Measure.map_apply heval hB, hall', Measure.map_apply heval hB]

private theorem measure_law_eq_of_finite_sample_mixtures {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (M : Ω → Measure E) (N : Ω' → Measure E) (hM : Measurable M) (hN : Measurable N)
    (hprobM : ∀ ω, M ω univ = 1) (hprobN : ∀ ω, N ω univ = 1)
    (h : ∀ (n : ℕ) (S : Set (Fin n → E)), MeasurableSet S →
      (∫⁻ ω, iidSamples (M ω) n S ∂P) = ∫⁻ ω, iidSamples (N ω) n S ∂Q) :
    P.map M = Q.map N :=
  measure_law_eq_of_infinite_sample_mixture P Q M N hM hN hprobM hprobN
    (finite_samples_determine_infinite_mixture P Q M N hM hN hprobM hprobN h)

private noncomputable def indexLaw (w : ℕ → ℝ≥0∞) : Measure ℕ :=
  fromWeights w id

private theorem fromWeights_univ {E : Type*} [MeasurableSpace E]
    (w : ℕ → ℝ≥0∞) (x : ℕ → E) :
    fromWeights w x univ = ∑' i, w i := by
  simp [fromWeights, Measure.sum_apply _ MeasurableSet.univ]

private theorem map_fromWeights {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (w : ℕ → ℝ≥0∞) (x : ℕ → E) {f : E → F} (hf : Measurable f) :
    (fromWeights w x).map f = fromWeights w (f ∘ x) := by
  unfold fromWeights
  rw [Measure.map_sum hf.aemeasurable]
  simp_rw [Measure.map_smul, Measure.map_dirac' hf, Function.comp_apply]

private theorem iid_fromWeights_eq_marked_indices {E : Type*} [MeasurableSpace E]
    (w : ℕ → ℝ≥0∞) (hw : (∑' i, w i) = 1) (x : ℕ → E) (n : ℕ) :
    iidSamples (fromWeights w x) n =
      (iidSamples (indexLaw w) n).map (fun indices i => x (indices i)) := by
  have hx : Measurable x := measurable_of_countable x
  have hm : (indexLaw w).map x = fromWeights w x := map_fromWeights w id hx
  have : IsProbabilityMeasure (fromWeights w x) := ⟨(fromWeights_univ w x).trans hw⟩
  have hfinite (_ : Fin n) : SigmaFinite ((indexLaw w).map x) := by rw [hm]; infer_instance
  unfold iidSamples
  rw [Measure.pi_map_pi (hμ := hfinite) (fun _ : Fin n => hx.aemeasurable)]
  simp only [hm]

private theorem pattern_mass_eq_index {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    (w : ℕ → ℝ≥0∞) (hw : (∑' i, w i) = 1) {x : ℕ → E}
    (hx : Set.InjOn x {i | w i ≠ 0}) (n : ℕ) (r : Fin n → Fin n) :
    iidSamples (fromWeights w x) n {y | firstIndex y = r} =
      iidSamples (indexLaw w) n {k | firstIndex k = r} := by
  classical
  let B := {i | w i ≠ 0}
  let g := fun (k : Fin n → ℕ) i => x (k i)
  have hg : Measurable g := measurable_of_countable g
  have hB : MeasurableSet B := trivial
  have hBcompl : indexLaw w Bᶜ = 0 := by
    rw [indexLaw, fromWeights, Measure.sum_apply_eq_zero]
    intro i
    by_cases hi : w i = 0
    · simp [hi]
    · have hnot : i ∉ Bᶜ := by simpa [B] using hi
      simp [Measure.smul_apply, indicator_of_notMem hnot]
  have hprob : IsProbabilityMeasure (indexLaw w) := ⟨(fromWeights_univ w id).trans hw⟩
  have hmass : indexLaw w B = 1 := by
    have h := measure_add_measure_compl hB (μ := indexLaw w)
    simpa [hBcompl] using h
  have hfull : iidSamples (indexLaw w) n (univ.pi (fun _ => B)) = 1 := by
    simp [iidSamples, Measure.pi_pi, hmass]
  have hfullAE : ∀ᵐ k ∂iidSamples (indexLaw w) n, ∀ i, w (k i) ≠ 0 := by
    have : IsProbabilityMeasure (iidSamples (indexLaw w) n) :=
      Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => indexLaw w)
    have hmem : ∀ᵐ k ∂iidSamples (indexLaw w) n, k ∈ univ.pi (fun _ => B) :=
      (mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi fun _ => hB)).2 hfull
    exact hmem.mono fun k hk i => hk i (mem_univ i)
  have hpattern : MeasurableSet {y : Fin n → E | firstIndex y = r} :=
    (measurable_firstIndex n) (measurableSet_singleton r)
  rw [iid_fromWeights_eq_marked_indices w hw x n, Measure.map_apply hg hpattern]
  apply measure_congr
  filter_upwards [hfullAE] with k hk
  apply propext
  change (firstIndex (fun i => x (k i)) = r) ↔ firstIndex k = r
  rw [firstIndex_congr_equalities (fun i j =>
    ⟨hx (hk i) (hk j), congrArg x⟩)]

private theorem firstIndex_marked_law {E : Type*} [MeasurableSpace E]
    (H : Measure E) [IsProbabilityMeasure H] {n : ℕ} (k : Fin n → ℕ) :
    (infiniteSamples H).map (fun x i => x (k i)) =
      (iidSamples H n).map (fun x i => x (firstIndex k i)) := by
  classical
  let r := firstIndex k
  let R := range r
  let idx := fun a : R => k a.1
  let project := fun x : R → E => fun i : Fin n => x ⟨r i, mem_range_self i⟩
  have hidx : Injective idx := by
    rintro ⟨a, i, rfl⟩ ⟨b, j, rfl⟩ heq
    apply Subtype.ext
    exact (firstIndex_same_block_iff k i j).2
      ((firstIndex_hits k i).symm.trans (heq.trans (firstIndex_hits k j)))
  have hleft : (infiniteSamples H).map (fun x (a : R) => x (idx a)) =
      Measure.infinitePi (fun _ : R => H) :=
    Measure.map_infinitePi_infinitePi_of_inj hidx
  have hright : (iidSamples H n).map (fun x (a : R) => x a.1) =
      Measure.infinitePi (fun _ : R => H) := by
    rw [iidSamples, ← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
  have hproject : Measurable project := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hcompose : project ∘ (fun (x : ℕ → E) (a : R) => x (idx a)) = (fun x i => x (k i)) := by
    funext x i
    exact congrArg x (firstIndex_hits k i)
  have hmleft : Measurable (fun (x : ℕ → E) (a : R) => x (idx a)) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hmright : Measurable (fun (x : Fin n → E) (a : R) => x a.1) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  rw [← hcompose, ← Measure.map_map hproject hmleft, hleft, ← hright,
    Measure.map_map hproject hmright]
  rfl

private theorem average_marked_sample {E : Type*} [MeasurableSpace E]
    (H : Measure E) [IsProbabilityMeasure H] (w : ℕ → ℝ≥0∞)
    (hw : (∑' j, w j) = 1) (n : ℕ) (S : Set (Fin n → E)) (hS : MeasurableSet S) :
    (∫⁻ x, iidSamples (fromWeights w x) n S ∂infiniteSamples H) =
      ∑ r : Fin n → Fin n,
        (iidSamples (indexLaw w) n {k | firstIndex k = r}) *
          ((iidSamples H n).map (fun x i => x (r i))) S := by
  classical
  let D := iidSamples (indexLaw w) n
  let F := fun (x : ℕ → E) (k : Fin n → ℕ) => (S.indicator (fun _ => (1 : ℝ≥0∞))) (fun i => x (k i))
  have hF : Measurable (uncurry F) := by
    apply (measurable_const.indicator hS).comp
    apply measurable_pi_iff.2
    intro i U hU
    change MeasurableSet ((fun p : (ℕ → E) × (Fin n → ℕ) => p.1 (p.2 i)) ⁻¹' U)
    rw [show (fun p : (ℕ → E) × (Fin n → ℕ) => p.1 (p.2 i)) ⁻¹' U =
        ⋃ j : ℕ, {p | p.2 i = j} ∩ {p | p.1 j ∈ U} by ext p; simp]
    refine MeasurableSet.iUnion fun j => ?_
    have hi : Measurable (fun p : (ℕ → E) × (Fin n → ℕ) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hj : Measurable (fun p : (ℕ → E) × (Fin n → ℕ) => p.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    exact (hi (measurableSet_singleton j)).inter (hj hU)
  have : IsProbabilityMeasure (indexLaw w) := ⟨(fromWeights_univ w id).trans hw⟩
  have : IsProbabilityMeasure D := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => indexLaw w)
  have : IsProbabilityMeasure (infiniteSamples H) := by unfold infiniteSamples; infer_instance
  have hfirst : ∀ x, iidSamples (fromWeights w x) n S = ∫⁻ k, F x k ∂D := by
    intro x
    rw [iid_fromWeights_eq_marked_indices w hw x n]
    symm
    have hg : Measurable (fun (k : Fin n → ℕ) i => x (k i)) := measurable_of_countable _
    rw [Measure.map_apply hg hS]
    simpa only [one_mul] using (lintegral_indicator_const_comp (μ := D) hg hS 1)
  simp_rw [hfirst]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hsecond : ∀ k : Fin n → ℕ, (∫⁻ x, F x k ∂infiniteSamples H) =
      ((iidSamples H n).map (fun x i => x (firstIndex k i))) S := by
    intro k
    rw [← firstIndex_marked_law]
    have hg : Measurable (fun (x : ℕ → E) i => x (k i)) :=
      measurable_pi_iff.2 fun _ => measurable_pi_apply _
    rw [Measure.map_apply hg hS]
    simpa only [one_mul] using (lintegral_indicator_const_comp (μ := infiniteSamples H) hg hS 1)
  simp_rw [hsecond]
  let G := fun (r : Fin n → Fin n) => ((iidSamples H n).map (fun x i => x (r i))) S
  change (∫⁻ k, G (firstIndex k) ∂D) = _
  rw [← lintegral_map (measurable_of_countable G) (measurable_of_countable firstIndex),
    lintegral_fintype]
  simp_rw [Measure.map_apply (measurable_of_countable firstIndex) (measurableSet_singleton _)]
  apply Finset.sum_congr rfl
  intro r _
  change G r * D {k | firstIndex k = r} = D {k | firstIndex k = r} * G r
  exact mul_comm _ _

private noncomputable def weightSum (w : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' i, w i

private theorem measurable_weightSum : Measurable weightSum :=
  Measurable.tsum measurable_pi_apply

private noncomputable def normalizedWeights (w : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞ :=
  if weightSum w = 1 then w else fun j => if j = 0 then 1 else 0

private theorem normalizedWeights_eq {w : ℕ → ℝ≥0∞} (h : weightSum w = 1) :
    normalizedWeights w = w := if_pos h

private theorem normalizedWeights_sum (w : ℕ → ℝ≥0∞) :
    weightSum (normalizedWeights w) = 1 := by
  by_cases h : weightSum w = 1
  · rwa [normalizedWeights_eq h]
  · rw [normalizedWeights, if_neg h, weightSum, tsum_eq_single 0]
    · simp
    · intro j hj
      simp [hj]

private theorem measurable_normalizedWeights : Measurable normalizedWeights :=
  Measurable.ite (measurable_weightSum (measurableSet_singleton 1)) measurable_id measurable_const

private noncomputable def repainted {E : Type*} [MeasurableSpace E]
    (wx : (ℕ → ℝ≥0∞) × (ℕ → E)) : Measure E :=
  fromWeights (normalizedWeights wx.1) wx.2

private theorem measurable_repainted {E : Type*} [MeasurableSpace E] :
    Measurable (repainted : ((ℕ → ℝ≥0∞) × (ℕ → E)) → Measure E) := by
  exact measurable_fromWeights
    (fun j => (measurable_pi_apply j).comp (measurable_normalizedWeights.comp measurable_fst))
    (fun j => (measurable_pi_apply j).comp measurable_snd)

private theorem repainted_prob {E : Type*} [MeasurableSpace E] (wx : (ℕ → ℝ≥0∞) × (ℕ → E)) :
    repainted wx univ = 1 :=
  (fromWeights_univ _ _).trans (normalizedWeights_sum wx.1)

private noncomputable def indexPatternMass (n : ℕ) (r : Fin n → Fin n) (w : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  iidSamples (indexLaw (normalizedWeights w)) n {k | firstIndex k = r}

private theorem measurable_indexPatternMass (n : ℕ) (r : Fin n → Fin n) :
    Measurable (indexPatternMass n r) := by
  have hm : Measurable (fun w => indexLaw (normalizedWeights w)) :=
    measurable_fromWeights
      (fun j => (measurable_pi_apply j).comp measurable_normalizedWeights)
      (fun _ => measurable_const)
  have hu (w : ℕ → ℝ≥0∞) : indexLaw (normalizedWeights w) univ = 1 :=
    (fromWeights_univ _ _).trans (normalizedWeights_sum w)
  exact (Measure.measurable_coe ((measurable_of_countable (firstIndex : (Fin n → ℕ) → Fin n → Fin n)) (measurableSet_singleton r))).comp
    (measurable_iidSamples _ hm hu n)

private theorem repainted_integral_formula {E : Type*} [MeasurableSpace E]
    (W : Measure (ℕ → ℝ≥0∞)) [IsProbabilityMeasure W] (H : Measure E) [IsProbabilityMeasure H]
    (n : ℕ) (S : Set (Fin n → E)) (hS : MeasurableSet S) :
    (∫⁻ wx, iidSamples (repainted wx) n S ∂(W.prod (infiniteSamples H))) =
      ∑ r : Fin n → Fin n, (∫⁻ w, indexPatternMass n r w ∂W) *
        ((iidSamples H n).map (fun x i => x (r i))) S := by
  classical
  have : IsProbabilityMeasure (infiniteSamples H) := by unfold infiniteSamples; infer_instance
  have hmeas : Measurable (fun wx => iidSamples (repainted wx) n S) :=
    (Measure.measurable_coe hS).comp (measurable_iidSamples _ measurable_repainted repainted_prob n)
  rw [lintegral_prod _ hmeas.aemeasurable]
  have heval (w : ℕ → ℝ≥0∞) :
      (∫⁻ x, iidSamples (repainted (w, x)) n S ∂infiniteSamples H) =
        ∑ r : Fin n → Fin n, indexPatternMass n r w *
          ((iidSamples H n).map (fun x i => x (r i))) S :=
    average_marked_sample H _ (normalizedWeights_sum w) n S hS
  simp_rw [heval]
  rw [lintegral_finsetSum _ (fun r _ => (measurable_indexPatternMass n r).mul_const _)]
  simp_rw [lintegral_mul_const _ (measurable_indexPatternMass n _)]

private theorem repainted_pattern_formula {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    (W : Measure (ℕ → ℝ≥0∞)) [IsProbabilityMeasure W] (H : Measure E) [IsProbabilityMeasure H]
    (hH : ∀ x, H {x} = 0) (n : ℕ) (r : Fin n → Fin n) :
    (∫⁻ wx, iidSamples (repainted wx) n {x | firstIndex x = r} ∂(W.prod (infiniteSamples H))) =
      ∫⁻ w, indexPatternMass n r w ∂W := by
  have : IsProbabilityMeasure (infiniteSamples H) := by unfold infiniteSamples; infer_instance
  have hs : MeasurableSet {x : Fin n → E | firstIndex x = r} :=
    (measurable_firstIndex n) (measurableSet_singleton r)
  have hm : Measurable (fun wx => iidSamples (repainted wx) n {x | firstIndex x = r}) :=
    (Measure.measurable_coe hs).comp (measurable_iidSamples _ measurable_repainted repainted_prob n)
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro w
  calc
    _ = ∫⁻ _ : ℕ → E, indexPatternMass n r w ∂infiniteSamples H := by
      apply lintegral_congr_ae
      filter_upwards [iid_locations_injective_ae H hH] with x hx
      exact pattern_mass_eq_index (normalizedWeights w) (normalizedWeights_sum w) hx.injOn n r
    _ = _ := by simp

private theorem fromWeights_firstMass_restrict {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : Measure E) (x : ℕ → E) :
    fromWeights (firstMass μ x) x = μ.restrict (range x) := by
  classical
  have hs := (countable_range x).measurableSet
  have hnull : (μ.restrict (range x)) (range x)ᶜ = 0 := by
    rw [Measure.restrict_apply' hs, compl_inter_self, measure_empty]
  have hweights : firstMass (μ.restrict (range x)) x = firstMass μ x := by
    funext j
    have hj : ({x j} : Set E) ∩ range x = {x j} :=
      inter_eq_left.2 (singleton_subset_iff.2 (mem_range_self j))
    unfold firstMass
    rw [Measure.restrict_apply' hs, hj]
  exact hweights ▸ fromWeights_firstMass x hnull

private theorem measurableSet_atomic_family {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (M : Ω → Measure E) (hM : Measurable M) (hp : ∀ ω, M ω univ = 1) :
    MeasurableSet {ω | PurelyAtomic (M ω)} := by
  obtain ⟨x, hx, hall⟩ := measurable_atom_enumeration M hM hp
  let w := fun ω => firstMass (M ω) (fun i => x i ω)
  have hw : Measurable (fun ω => weightSum (w ω)) :=
    measurable_weightSum.comp (measurable_pi_iff.2 fun n => measurable_firstMass hM hp hx n)
  have heq : {ω | PurelyAtomic (M ω)} = {ω | weightSum (w ω) = 1} := by
    ext ω
    have hm : weightSum (w ω) = M ω (range (fun i => x i ω)) := by
      rw [weightSum, ← fromWeights_univ _ (fun i => x i ω), fromWeights_firstMass_restrict,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [mem_ofPred_eq, mem_ofPred_eq, hm]
    have hs := (countable_range (fun i => x i ω)).measurableSet
    refine ⟨fun h => ?_, fun h => ⟨range (fun i => x i ω), countable_range (fun i => x i ω), ?_⟩⟩
    · simpa [null_compl_range_of_atomic h (hall ω), hp ω] using
        (measure_add_measure_compl hs (μ := M ω))
    · rw [measure_compl hs (by rw [h]; exact ENNReal.one_ne_top), hp ω, h, tsub_self]
  rw [heq]
  exact hw (measurableSet_singleton 1)

private noncomputable def asProbability {E : Type*} [MeasurableSpace E] [Nonempty E]
    (μ : Measure E) : Measure E :=
  if μ univ = 1 then μ else Measure.dirac (Classical.choice ‹Nonempty E›)

private theorem asProbability_eq {E : Type*} [MeasurableSpace E] [Nonempty E]
    {μ : Measure E} (h : μ univ = 1) : asProbability μ = μ := if_pos h

private theorem asProbability_univ {E : Type*} [MeasurableSpace E] [Nonempty E]
    (μ : Measure E) : asProbability μ univ = 1 := by
  unfold asProbability
  split
  · assumption
  · exact Measure.dirac_apply_of_mem (mem_univ _)

private theorem measurable_asProbability {E : Type*} [MeasurableSpace E] [Nonempty E] :
    Measurable (asProbability : Measure E → Measure E) :=
  Measurable.ite ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1))
    measurable_id measurable_const

private theorem atomic_ae_of_law_eq {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) (Q : Measure Ω') {M : Ω → Measure E} {N : Ω' → Measure E}
    (hM : Measurable M) (hN : Measurable N) (hPM : ∀ ω, M ω univ = 1)
    (hPN : ∀ ω, N ω univ = 1) (h : P.map M = Q.map N)
    (ha : ∀ᵐ ω ∂Q, PurelyAtomic (N ω)) : ∀ᵐ ω ∂P, PurelyAtomic (M ω) := by
  have hs := measurableSet_atomic_family (asProbability : Measure E → Measure E) measurable_asProbability
    asProbability_univ
  have ha' : ∀ᵐ ω ∂Q, PurelyAtomic (asProbability (N ω)) :=
    ha.mono fun ω hω => by
      rwa [asProbability_eq (hPN ω)]
  have hp : ∀ᵐ μ ∂(Q.map N), PurelyAtomic (asProbability μ) :=
    (ae_map_iff hN.aemeasurable hs).2 ha'
  rw [← h] at hp
  exact ((ae_map_iff hM.aemeasurable hs).1 hp).mono fun ω hω => by
    rwa [asProbability_eq (hPM ω)] at hω

private theorem iid_integrals_of_law_eq {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [Nonempty E]
    (P : Measure Ω) (Q : Measure Ω') {M : Ω → Measure E} {N : Ω' → Measure E}
    (hM : Measurable M) (hN : Measurable N) (hPM : ∀ ω, M ω univ = 1)
    (hPN : ∀ ω, N ω univ = 1) (h : P.map M = Q.map N)
    (n : ℕ) (S : Set (Fin n → E)) (hS : MeasurableSet S) :
    (∫⁻ ω, iidSamples (M ω) n S ∂P) = ∫⁻ ω, iidSamples (N ω) n S ∂Q := by
  let f := fun μ : Measure E => iidSamples (asProbability μ) n S
  have hf : Measurable f := (Measure.measurable_coe hS).comp
    (measurable_iidSamples _ measurable_asProbability asProbability_univ n)
  have hleft : (∫⁻ μ, f μ ∂P.map M) = ∫⁻ ω, iidSamples (M ω) n S ∂P := by
    rw [lintegral_map hf hM]
    simp [f, asProbability_eq, hPM]
  have hright : (∫⁻ μ, f μ ∂Q.map N) = ∫⁻ ω, iidSamples (N ω) n S ∂Q := by
    rw [lintegral_map hf hN]
    simp [f, asProbability_eq, hPN]
  rw [← hleft, h, hright]

private theorem firstMass_injOn {E : Type*} [MeasurableSpace E] (μ : Measure E) (x : ℕ → E) :
    Set.InjOn x {i | firstMass μ x i ≠ 0} := by
  classical
  have hne (i j : ℕ) (hij : i < j) (hj : firstMass μ x j ≠ 0) : x i ≠ x j := by
    intro h
    apply hj
    unfold firstMass
    rw [if_neg]
    intro hall
    exact hall ⟨i, hij⟩ h
  intro i hi j hj heq
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hne i j h hj heq).elim
  · rfl
  · exact (hne j i h hi heq.symm).elim

private theorem repainted_law_eq_raw {E : Type*} [MeasurableSpace E]
    (W : Measure (ℕ → ℝ≥0∞)) [IsProbabilityMeasure W]
    (H : Measure E) [IsProbabilityMeasure H] (hW : W {w | weightSum w = 1} = 1) :
    (W.prod (infiniteSamples H)).map repainted =
      (W.prod (infiniteSamples H)).map (fun wx => fromWeights wx.1 wx.2) := by
  have : IsProbabilityMeasure (infiniteSamples H) := by unfold infiniteSamples; infer_instance
  have hconull : ∀ᵐ w ∂W, weightSum w = 1 :=
    (mem_ae_iff_prob_eq_one (measurable_weightSum (measurableSet_singleton 1))).2 hW
  have hfst : MeasurePreserving Prod.fst (W.prod (infiniteSamples H)) W := measurePreserving_fst
  apply Measure.map_congr
  filter_upwards [hfst.quasiMeasurePreserving.ae hconull] with wx hw
  change fromWeights (normalizedWeights wx.1) wx.2 = _
  rw [normalizedWeights_eq hw]

private theorem independent_locations_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Ω → Measure E)
    (hM : Measurable M) (hPM : ∀ ω, M ω univ = 1)
    (H : Measure E) [IsProbabilityMeasure H] (hH : ∀ x, H {x} = 0) :
    HasIndependentLocations P M H ↔ (∀ᵐ ω ∂P, PurelyAtomic (M ω)) ∧ EqualityPatternMoments P M H := by
  classical
  have hL : IsProbabilityMeasure (infiniteSamples H) := by unfold infiniteSamples; infer_instance
  constructor
  · rintro ⟨W, hWu, hWnorm, hWlaw⟩
    have : IsProbabilityMeasure W := ⟨hWu⟩
    let Q := W.prod (infiniteSamples H)
    have hEqual : P.map M = Q.map repainted :=
      hWlaw.trans (repainted_law_eq_raw W H hWnorm).symm
    refine ⟨atomic_ae_of_law_eq P Q hM measurable_repainted hPM repainted_prob hEqual
      (Filter.Eventually.of_forall fun wx => atomic_fromWeights _ _), ?_⟩
    intro n S hS
    rw [iid_integrals_of_law_eq P Q hM measurable_repainted hPM repainted_prob hEqual n S hS,
      repainted_integral_formula W H n S hS]
    apply Finset.sum_congr rfl
    intro r _
    have hr : MeasurableSet {x : Fin n → E | firstIndex x = r} :=
      (measurable_firstIndex n) (measurableSet_singleton r)
    rw [iid_integrals_of_law_eq P Q hM measurable_repainted hPM repainted_prob hEqual n _ hr,
      repainted_pattern_formula W H hH n r]
  · rintro ⟨hatomic, hmoment⟩
    obtain ⟨x, hx, hcover⟩ := measurable_atom_enumeration M hM hPM
    let w := fun ω => firstMass (M ω) (fun i => x i ω)
    have hw : Measurable w := measurable_pi_iff.2 fun j => measurable_firstMass hM hPM hx j
    let W := P.map w
    have : IsProbabilityMeasure W := Measure.isProbabilityMeasure_map hw.aemeasurable
    have hrep : ∀ᵐ ω ∂P, fromWeights (w ω) (fun i => x i ω) = M ω := by
      filter_upwards [hatomic] with ω hω
      exact fromWeights_firstMass _ (null_compl_range_of_atomic hω (hcover ω))
    have hnorm : ∀ᵐ ω ∂P, weightSum (w ω) = 1 := by
      filter_upwards [hrep] with ω hω
      rw [weightSum, ← fromWeights_univ _ (fun i => x i ω), hω, hPM ω]
    have hWnorm : W {w | weightSum w = 1} = 1 := by
      have hevent := measurable_weightSum (measurableSet_singleton (1 : ℝ≥0∞))
      change (P.map w) (weightSum ⁻¹' {1}) = 1
      rw [Measure.map_apply hw hevent]
      exact (mem_ae_iff_prob_eq_one (hw hevent)).1 hnorm
    let Q := W.prod (infiniteSamples H)
    have hQ : IsProbabilityMeasure Q := inferInstance
    have hpat (n : ℕ) (r : Fin n → Fin n) :
        (∫⁻ ω, iidSamples (M ω) n {x | firstIndex x = r} ∂P) =
          ∫⁻ w, indexPatternMass n r w ∂W := by
      rw [lintegral_map (measurable_indexPatternMass n r) hw]
      apply lintegral_congr_ae
      filter_upwards [hrep, hnorm] with ω hω hωn
      rw [← hω]
      exact (pattern_mass_eq_index (w ω) hωn (firstMass_injOn (M ω) (fun i => x i ω)) n r).trans
        (by rw [indexPatternMass, normalizedWeights_eq hωn])
    have hEqual : P.map M = Q.map repainted := by
      apply measure_law_eq_of_finite_sample_mixtures P Q M repainted hM measurable_repainted
        hPM repainted_prob
      intro n S hS
      rw [hmoment n S hS, repainted_integral_formula W H n S hS]
      simp_rw [hpat]
    exact ⟨W, measure_univ, hWnorm, hEqual.trans (repainted_law_eq_raw W H hWnorm)⟩

end OMA.S_mo_295237

theorem OMA.solution : type_of% @OMA.S_mo_295237.main := by
  intro Ω E _ _ _ _ P _ M hM hPM
  refine ⟨OMA.S_mo_295237.atomic_iff_stickBreaking P M hM hPM, ?_⟩
  intro H _ hH
  exact OMA.S_mo_295237.independent_locations_iff P M hM hPM H hH
