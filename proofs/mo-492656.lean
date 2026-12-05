import OMAStatements.S_mo_492656

noncomputable section
open Set Filter MeasurableSpace MeasureTheory Cardinal
open scoped Topology NNReal Cardinal
namespace OMA.S_mo_492656

theorem exists_non_borel : ∃ A : Set unitInterval, ¬ MeasurableSet A := by
  by_contra! hall
  have hsmall : #{s : Set unitInterval | MeasurableSet s} ≤ 𝔠 := by
    have h := cardinal_measurableSet_le_continuum
      ((countable_countableGeneratingSet (α:=unitInterval)).le_aleph0.trans aleph0_le_continuum)
    let P := fun m : MeasurableSpace unitInterval => #{s : Set unitInterval | @MeasurableSet _ m s} ≤ 𝔠
    exact (congrArg P (generateFrom_countableGeneratingSet (α:=unitInterval))).mp h
  have e : {s : Set unitInterval | MeasurableSet s} = Set.univ := Set.eq_univ_of_forall hall
  rw [e,mk_univ,mk_set,mk_Icc_real (by norm_num : (0:ℝ) < 1)] at hsmall
  exact (cantor 𝔠).not_ge hsmall

def subjoin {I E : Type*} (m : I → MeasurableSpace E) (S : Set I) : MeasurableSpace E :=
  ⨆ i : S, m i

theorem subjoin_mono {I E : Type*} {m : I → MeasurableSpace E} {S T : Set I} (h : S ⊆ T) :
    subjoin m S ≤ subjoin m T := iSup_le fun i => le_iSup (fun j : T => m j) ⟨i.1,h i.2⟩

theorem countable_subjoin {I E : Type*} {m : I → MeasurableSpace E} {U : Set E}
    (hu : MeasurableSet[iSup m] U) : ∃ S : Set I, S.Countable ∧ MeasurableSet[subjoin m S] U := by
  rw [measurableSet_iSup] at hu
  induction hu with
  | basic u hu =>
    obtain ⟨i,hi⟩ := hu
    exact ⟨{i},countable_singleton i,(le_iSup (fun j : ({i} : Set I) => m j) ⟨i,by simp⟩) u hi⟩
  | empty => exact ⟨∅,countable_empty,@MeasurableSet.empty E (subjoin m ∅)⟩
  | compl u _ ih =>
    obtain ⟨S,hs,hm⟩ := ih
    exact ⟨S,hs,hm.compl⟩
  | iUnion f _ ih =>
    choose S hs hm using ih
    refine ⟨⋃ n, S n,countable_iUnion hs,MeasurableSet.iUnion fun n => ?_⟩
    exact subjoin_mono (subset_iUnion S n) _ (hm n)

theorem static_factorization {E X M : Type*} [MeasurableSpace X] [mM : MeasurableSpace M]
    [StandardBorelSpace M] [Nonempty E] {η : ℝ≥0 → E → X} (f : E → M)
    (hf : Measurable[⨆ s, (inferInstance : MeasurableSpace X).comap (η s)] f) :
    ∃ (t : ℕ → ℝ≥0) (F : (ℕ → X) → M), Measurable F ∧ ∀ q, f q = F (fun i => η (t i) q) := by
  classical
  letI : Nonempty M := ⟨f (Classical.arbitrary E)⟩
  let m := fun s => (inferInstance : MeasurableSpace X).comap (η s)
  let G := countableGeneratingSet M
  have hc (u : G) : ∃ S : Set ℝ≥0, S.Countable ∧ MeasurableSet[subjoin m S] (f ⁻¹' u) :=
    countable_subjoin (hf (measurableSet_countableGeneratingSet u.2))
  choose S hs hm using hc
  letI : Countable G := (countable_countableGeneratingSet (α:=M)).to_subtype
  let T : Set ℝ≥0 := insert 0 (⋃ u, S u)
  have hT : T.Countable := (countable_iUnion hs).insert 0
  obtain ⟨t,ht⟩ := hT.exists_eq_range (Set.insert_nonempty ..)
  let obs := fun (q : E) (n : ℕ) => η (t n) q
  let pre := (inferInstance : MeasurableSpace (ℕ → X)).comap obs
  have hle (u : G) : subjoin m (S u) ≤ pre := by
    apply iSup_le
    intro i
    have hi : (i : ℝ≥0) ∈ T := Set.mem_insert_of_mem _ (Set.mem_iUnion_of_mem u i.2)
    rw [ht] at hi
    obtain ⟨n,hn⟩ := hi
    change (inferInstance : MeasurableSpace X).comap (η i) ≤ pre
    rw [← hn]
    exact MeasurableSpace.comap_le_comap_pi (g := fun j => η (t j)) n
  have hf' : Measurable[pre] f := by
    change @Measurable _ _ pre mM f
    rw [← generateFrom_countableGeneratingSet (α:=M)]
    exact measurable_generateFrom fun u hu => hle ⟨u,hu⟩ _ (hm ⟨u,hu⟩)
  obtain ⟨F,hF,e⟩ := hf'.exists_eq_measurable_comp
  exact ⟨t,F,hF,fun q => congrFun e q⟩

abbrev Obs := unitInterval × ℝ

def moment (q : unitInterval) : ℝ≥0 := ⟨q.1,q.2.1⟩
theorem moment_cont : Continuous moment := continuous_subtype_val.subtype_mk _
theorem moment_inj : Function.Injective moment := fun _ _ h => Subtype.ext (congrArg (fun x : ℝ≥0 => (x : ℝ)) h)

open Classical in
def marker (A : Set unitInterval) (q : unitInterval) : ℝ := if q ∈ A then 1 else 0
def path (A : Set unitInterval) (s : ℝ≥0) (q : unitInterval) : Obs :=
  (q,if s < 2 then 0 else marker A q)
open Classical in
def process (A : Set unitInterval) (z : ℝ≥0 × unitInterval) : ℝ :=
  if z.1 = moment z.2 ∧ z.2 ∈ A then 1 else 0

theorem path_right (A : Set unitInterval) (q : unitInterval) (t : ℝ≥0) :
    ContinuousWithinAt (fun s => path A s q) (Ici t) t := by
  by_cases ht : t < 2
  · apply (continuousWithinAt_const (b := (q,(0:ℝ)))).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs
      simp [path,hs]
    · simp [path,ht]
  · apply (continuousWithinAt_const (b := (q,marker A q))).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Prod.ext rfl (if_neg (not_lt.mpr ((le_of_not_gt ht).trans hs)))
    · simp [path,ht]

theorem past_has_borel (A : Set unitInterval) (t : ℝ≥0) :
    (inferInstance : MeasurableSpace unitInterval) ≤ info (path A) t := by
  have he : Measurable[info (path A) t] (path A 0) :=
    Measurable.of_comap_le (le_iSup (fun s : Iic t => (inferInstance : MeasurableSpace Obs).comap (path A s)) ⟨0,(show (0:ℝ≥0) ≤ t from zero_le)⟩)
  exact (show Measurable[info (path A) t] (id : unitInterval → unitInterval) from measurable_fst.comp he).comap_le.trans_eq' (by simp)

theorem bounded_info (A : Set unitInterval) : info (path A) 1 = (inferInstance : MeasurableSpace unitInterval) := by
  apply le_antisymm _ (past_has_borel A 1)
  apply iSup_le
  intro s
  have hs : (s : ℝ≥0) < 2 := lt_of_le_of_lt s.2 (by norm_num)
  change (inferInstance : MeasurableSpace Obs).comap (path A s) ≤ _
  apply Measurable.comap_le
  change Measurable (fun q : unitInterval => (q,if (s : ℝ≥0) < 2 then (0:ℝ) else marker A q))
  simp only [if_pos hs]
  fun_prop

theorem adapted (A : Set unitInterval) (s : ℝ≥0) :
    Measurable[info (path A) s] (fun q => process A (s,q)) := by
  classical
  have he : MeasurableSet {q : unitInterval | s = moment q ∧ q ∈ A} := by
    by_cases h : ∃ q : unitInterval, s = moment q ∧ q ∈ A
    · obtain ⟨q,hq⟩ := h
      have eqs : {y | s = moment y ∧ y ∈ A} = {q} := by
        ext y
        exact ⟨fun hy => moment_inj (hy.1.symm.trans hq.1),fun e => by simpa [Set.mem_singleton_iff.mp e] using hq⟩
      rw [eqs]; exact measurableSet_singleton _
    · simpa only [show {q : unitInterval | s = moment q ∧ q ∈ A} = ∅ from Set.eq_empty_iff_forall_notMem.mpr (by simpa using h)] using MeasurableSet.empty
  exact (Measurable.ite he measurable_const measurable_const).mono (past_has_borel A s) le_rfl

theorem jointly (A : Set unitInterval) :
    Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (allInfo (path A))] (process A) := by
  have obs (s : ℝ≥0) : Measurable[allInfo (path A)] (path A s) := Measurable.of_comap_le (le_iSup (fun r => (inferInstance : MeasurableSpace Obs).comap (path A r)) s)
  have qi : Measurable[allInfo (path A)] (id : unitInterval → unitInterval) := measurable_fst.comp (obs 0)
  have mark : Measurable[allInfo (path A)] (marker A) := by
    simpa only [Function.comp_def,path,lt_irrefl,if_false] using measurable_snd.comp (obs 2)
  have ma : MeasurableSet[allInfo (path A)] A := by
    have eq : A = marker A ⁻¹' {1} := by ext q; by_cases h : q ∈ A <;> simp [marker,h]
    exact (congrArg (fun U => MeasurableSet[allInfo (path A)] U) eq).mpr (mark (measurableSet_singleton 1))
  have joint (m : MeasurableSpace unitInterval) (hi : @Measurable _ _ m _ moment)
      (hA : MeasurableSet[m] A) :
      Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod m] (process A) := by
    letI : MeasurableSpace unitInterval := m
    have h : Measurable fun z : ℝ≥0 × unitInterval => moment z.2 :=
      hi.comp measurable_snd
    exact Measurable.ite ((measurableSet_eq_fun measurable_fst h).inter (measurable_snd hA)) measurable_const measurable_const
  exact joint _ (moment_cont.measurable.comp qi) ma

theorem no_rep (A : Set unitInterval) (hA : ¬ MeasurableSet A) :
    ¬ StoppedRepresentation (path A) (process A) := by
  rintro ⟨seq,F,hF,hr⟩
  have hf : Measurable (fun q : unitInterval => F (moment q, fun _ : ℕ => (q,(0:ℝ)))) :=
    hF.comp (moment_cont.measurable.prodMk (measurable_pi_lambda _ fun _ => measurable_id.prodMk measurable_const))
  apply hA
  have e : A = (fun q : unitInterval => F (moment q,fun _ : ℕ => (q,(0:ℝ)))) ⁻¹' {1} := by
    ext q
    have ht : moment q ≤ 1 := q.2.2
    have hs (n : ℕ) : min (seq n) 1 < 2 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
    have h := hr (moment q) 1 ht q
    simp only [min_eq_left ht,path,if_pos (hs _)] at h
    change q ∈ A ↔ F (moment q,fun _ : ℕ => (q,(0:ℝ))) = 1
    rw [← h]
    by_cases hm : q ∈ A <;> simp [process,hm]
  exact e ▸ hf (measurableSet_singleton 1)

theorem no_prog (A : Set unitInterval) (hA : ¬ MeasurableSet A) :
    ¬ Measurable[(inferInstance : MeasurableSpace (Iic (1:ℝ≥0))).prod (info (path A) 1)]
        (fun z : Iic (1:ℝ≥0) × unitInterval => process A (z.1.1,z.2)) := by
  rw [bounded_info]
  intro h
  have hd : Measurable (fun q : unitInterval => (⟨moment q, q.2.2⟩ : Iic (1:ℝ≥0))) :=
    moment_cont.measurable.subtype_mk
  have he := h.comp (hd.prodMk measurable_id)
  apply hA
  have e : A = (fun q : unitInterval => process A (moment q,q)) ⁻¹' {1} := by
    ext q; by_cases hq : q ∈ A <;> simp [process,hq]
  exact e ▸ he (measurableSet_singleton 1)

theorem full : ∃ (η : ℝ≥0 → unitInterval → Obs) (θ : ℝ≥0 × unitInterval → ℝ),
    (∀ q t, ContinuousWithinAt (fun s => η s q) (Ici t) t) ∧
    Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (allInfo η)] θ ∧
    (∀ t, Measurable[info η t] (fun q => θ (t,q))) ∧
    ¬ StoppedRepresentation η θ ∧
    ¬ Measurable[(inferInstance : MeasurableSpace (Iic (1:ℝ≥0))).prod (info η 1)]
      (fun z : Iic (1:ℝ≥0) × unitInterval => θ (z.1.1,z.2)) := by
  obtain ⟨A,hA⟩ := exists_non_borel
  exact ⟨path A,process A,path_right A,jointly A,adapted A,no_rep A hA,no_prog A hA⟩

end OMA.S_mo_492656

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492656.main) := by
  intro h
  obtain ⟨η,θ,hr,hj,ha,hn,_⟩ := OMA.S_mo_492656.full
  exact hn ((h.2 unitInterval OMA.S_mo_492656.Obs ℝ η θ hr hj ha).1)
