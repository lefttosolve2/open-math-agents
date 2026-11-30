import OMAStatements.S_mo_308148

open Set Topology CantorBendixson Cardinal
open scoped OnePoint

namespace MO308148

universe u

private theorem maps_derivative {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) (a : Ordinal.{u}) :
    f '' iteratedDerivedSet (univ : Set X) a ⊆ iteratedDerivedSet (univ : Set Y) a := by
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    rw [iteratedDerivedSet_succ, iteratedDerivedSet_succ,
      (isClosed_iteratedDerivedSet isClosed_univ a).relDerivedSet_eq,
      (isClosed_iteratedDerivedSet isClosed_univ a).relDerivedSet_eq]
    exact (hf.image_derivedSet hi).trans (derivedSet_mono _ _ ih)
  | limit a ha ih =>
    rw [iteratedDerivedSet_limit ha, iteratedDerivedSet_limit ha]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iInter.mpr fun b => ih b b.property
      (mem_image_of_mem f (mem_iInter.mp hx b))

private theorem infty_accumulates {I : Type u} {Y : I → Type u}
    [∀ i, TopologicalSpace (Y i)] (f : ℕ → Sigma Y)
    (hf : Function.Injective (Sigma.fst ∘ f)) :
    (∞ : OnePoint (Sigma Y)) ∈ derivedSet (range fun m => (f m : OnePoint (Sigma Y))) := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have hcont : Continuous (Sigma.fst : Sigma Y → I) := by
    exact continuous_def.mpr fun s _ => isOpen_sigma_fst_preimage s
  have hc : (∞ : OnePoint (Sigma Y)) ∈ closure (range fun m => (f m : OnePoint (Sigma Y))) := by
    rw [mem_closure_iff]
    intro U hU hinf
    have hK := ((OnePoint.isOpen_iff_of_mem hinf).mp hU).2
    have hs := (hK.image hcont).finite_of_discrete
    obtain ⟨m, hm⟩ := (hs.preimage (f := Sigma.fst ∘ f) hf.injOn).exists_notMem
    refine ⟨(f m : OnePoint (Sigma Y)), ?_, mem_range_self m⟩
    by_contra hn
    exact hm ⟨f m, hn, rfl⟩
  rw [closure_eq_self_union_derivedSet] at hc
  exact hc.resolve_left (by simp)

private structure Ranked (a : Ordinal.{u}) where
  carrier : Type u
  topology : TopologicalSpace carrier
  t2 : @T2Space carrier topology
  compact : @CompactSpace carrier topology
  point : carrier
  high : point ∈ @iteratedDerivedSet carrier topology univ a

private noncomputable abbrev height {a : Ordinal.{u}} (i : a.ToType) : Ordinal.{u} := i.toOrd.val

-- Infinitely many copies of each lower-rank space make infinity survive every lower stage.
private noncomputable def assemble {a : Ordinal.{u}} (P : ∀ i : a.ToType, Ranked (height i)) : Ranked a := by
  let Y (i : a.ToType × ℕ) := (P i.1).carrier
  letI (i : a.ToType × ℕ) : TopologicalSpace (Y i) := (P i.1).topology
  haveI (i : a.ToType × ℕ) : CompactSpace (Y i) := (P i.1).compact
  haveI (i : a.ToType × ℕ) : T2Space (Y i) := (P i.1).t2
  haveI : WeaklyLocallyCompactSpace (Sigma Y) := ⟨fun x => by
    refine ⟨range (Sigma.mk x.1), isCompact_range continuous_sigmaMk, ?_⟩
    exact isOpen_range_sigmaMk.mem_nhds ⟨x.2, by cases x; rfl⟩⟩
  let X := OnePoint (Sigma Y)
  refine ⟨X, inferInstanceAs (TopologicalSpace (OnePoint (Sigma Y))),
    inferInstanceAs (T2Space (OnePoint (Sigma Y))),
    inferInstanceAs (CompactSpace (OnePoint (Sigma Y))), ∞, ?_⟩
  have hstep (b : Ordinal.{u}) (hba : b < a) :
      (∞ : X) ∈ iteratedDerivedSet (univ : Set X) (b + 1) := by
    let i := Ordinal.ToType.mk ⟨b, hba⟩
    have hi : height i = b :=
      congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨b, hba⟩)
    let f (m : ℕ) : Sigma Y := ⟨(i, m), (P i).point⟩
    have hf : Function.Injective (Sigma.fst ∘ f) := fun _ _ h => congrArg Prod.snd h
    rw [iteratedDerivedSet_succ, (isClosed_iteratedDerivedSet isClosed_univ b).relDerivedSet_eq]
    apply derivedSet_mono _ _ _ (infty_accumulates f hf)
    rintro _ ⟨m, rfl⟩
    let e : Y (i, m) → X := fun y => (⟨(i, m), y⟩ : Sigma Y)
    have hc : Continuous e := OnePoint.continuous_coe.comp continuous_sigmaMk
    have he : Function.Injective e := OnePoint.coe_injective.comp sigma_mk_injective
    have hp : (P i).point ∈ iteratedDerivedSet (univ : Set (Y (i, m))) b :=
      hi ▸ (P i).high
    exact maps_derivative hc he b (mem_image_of_mem e hp)
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one b _ => exact hstep b (by simp)
  | limit b hb _ =>
    rw [iteratedDerivedSet_limit hb]
    exact mem_iInter.mpr fun c => iteratedDerivedSet_antitone univ
      (by simp : c.val ≤ c.val + 1) (hstep c c.property)

private theorem below_first_uncountable (a : Ordinal.{u}) :
    a < (ℵ₁ : Cardinal.{u}).ord ↔ Countable a.ToType := by
  rw [Cardinal.lt_ord, Cardinal.lt_aleph_one_iff, ← Cardinal.mk_toType, Cardinal.mk_le_aleph0_iff]

private theorem countable_ranked (a : Ordinal.{u}) (ha : a < (ℵ₁ : Cardinal.{u}).ord) :
    ∃ P : Ranked a, Countable P.carrier := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    have : Countable a.ToType := (below_first_uncountable a).mp ha
    have h (i : a.ToType) : ∃ P : Ranked (height i), Countable P.carrier :=
      ih _ i.toOrd.property (i.toOrd.property.trans ha)
    choose P hP using h
    refine ⟨assemble P, ?_⟩
    have (i : a.ToType × ℕ) : Countable (P i.1).carrier := hP i.1
    change Countable (Option (Σ i : a.ToType × ℕ, (P i.1).carrier))
    infer_instance

-- A set meeting each summand in at most one point is relatively closed away from infinity.
private theorem compactification_borel {I : Type u} {Y : I → Type u}
    [∀ i, TopologicalSpace (Y i)] [∀ i, T1Space (Y i)] [∀ i, Countable (Y i)]
    (s : Set (OnePoint (Sigma Y))) : @MeasurableSet _ (borel _) s := by
  let : MeasurableSpace (OnePoint (Sigma Y)) := borel _
  have : BorelSpace (OnePoint (Sigma Y)) := ⟨rfl⟩
  have : T1Space (Sigma Y) := ⟨fun ⟨i, y⟩ => by
    rw [← image_singleton]
    exact isClosedMap_sigmaMk _ isClosed_singleton⟩
  choose code hcode using fun i => exists_injective_nat (Y i)
  let F (n : ℕ) : Set (OnePoint (Sigma Y)) :=
    (fun x : Sigma Y => (x : OnePoint (Sigma Y))) ''
      {x | (x : OnePoint (Sigma Y)) ∈ s ∧ code x.1 x.2 = n}
  have hclosed (n : ℕ) : IsClosed (insert ∞ (F n)) := by
    apply (OnePoint.isClosed_iff_of_mem (mem_insert ∞ (F n))).mpr
    apply isClosed_sigma_iff.mpr
    intro i
    have hsub : (Sigma.mk i ⁻¹'
        ((fun x : Sigma Y => (x : OnePoint (Sigma Y))) ⁻¹' insert ∞ (F n))).Subsingleton := by
      intro x hx y hy
      have hkey {z : Y i} (hz : (⟨i, z⟩ : Sigma Y) ∈
          (fun x : Sigma Y => (x : OnePoint (Sigma Y))) ⁻¹' insert ∞ (F n)) :
          code i z = n := by
        change ((⟨i, z⟩ : Sigma Y) : OnePoint (Sigma Y)) ∈ insert ∞ (F n) at hz
        rcases mem_insert_iff.mp hz with he | ⟨w, hw, he⟩
        · exact (OnePoint.coe_ne_infty _ he).elim
        · have hwz := OnePoint.coe_injective he
          subst w
          exact hw.2
      exact hcode i ((hkey hx).trans (hkey hy).symm)
    rcases hsub.eq_empty_or_singleton with he | ⟨x, he⟩
    · rw [he]; exact isClosed_empty
    · rw [he]; exact isClosed_singleton
  have hm (n : ℕ) : MeasurableSet (F n) := by
    have h : F n = insert ∞ (F n) \ {∞} := by
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro hx
        exact ⟨Or.inr hx, fun he => OnePoint.infty_notMem_image_coe (he ▸ hx)⟩
      · rintro ⟨he | hx, hn⟩
        · exact (hn he).elim
        · exact hx
    rw [h]
    exact (hclosed n).measurableSet.diff OnePoint.isClosed_infty.measurableSet
  have hpart : s = (⋃ n, F n) ∪ (s ∩ {∞}) := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [F]
    | coe x => simp [F, OnePoint.coe_ne_infty, OnePoint.coe_injective.eq_iff]
  rw [hpart]
  refine (MeasurableSet.iUnion hm).union ?_
  rcases (subsingleton_singleton.anti (inter_subset_right : s ∩ {∞} ⊆ {∞})).eq_empty_or_singleton
    with he | ⟨x, he⟩
  · rw [he]; exact MeasurableSet.empty
  · rw [he]; exact isClosed_singleton.measurableSet

end MO308148

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308148.main) := by
  intro h
  let a := (ℵ₁ : Cardinal).ord
  have hP (i : a.ToType) := MO308148.countable_ranked (MO308148.height i) i.toOrd.property
  choose P hcount using hP
  let Z := MO308148.assemble P
  let := Z.topology
  have := Z.t2
  have := Z.compact
  have hm (s : Set Z.carrier) : @MeasurableSet _ (borel _) s := by
    let Y (i : a.ToType × ℕ) := (P i.1).carrier
    let (i : a.ToType × ℕ) : TopologicalSpace (Y i) := (P i.1).topology
    have (i : a.ToType × ℕ) : T1Space (Y i) := @T2Space.t1Space _ (P i.1).topology (P i.1).t2
    have (i : a.ToType × ℕ) : Countable (Y i) := hcount i.1
    exact MO308148.compactification_borel s
  obtain ⟨b, hb, he⟩ := (h Z.carrier).mp hm
  have hba : b < a := (MO308148.below_first_uncountable b).mpr hb
  have hp := iteratedDerivedSet_antitone (univ : Set Z.carrier) hba.le Z.high
  rw [he] at hp
  exact hp
