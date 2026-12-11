import OMAStatements.S_mo_428942

/- Crux: For every ordinal o : Ordinal.{u} with ℵ₀ < o.cof, there exists
a set C : Set (Iio o) such that IsClub C and, for every b : Iio o,
if b ∈ C then b.val.cof < o.cof. -/

open Cardinal Order Set OMA.S_mo_428942

universe u

private def accumulation {A : Type*} [LT A] (S : Set A) : Set A :=
  {a | ∀ b < a, ∃ c ∈ S, b < c ∧ c < a}

private theorem club_accumulation {A : Type*} [LinearOrder A] [WellFoundedLT A]
    [NoMaxOrder A] {S : Set A} (hA : ℵ₀ < Order.cof A) (hS : IsCofinal S) :
    IsClub (accumulation S) := by
  classical
  constructor
  · intro T hT _ _ a ha b hb
    obtain ⟨d, hdT, hbd⟩ := (lt_isLUB_iff ha).1 hb
    obtain ⟨c, hc, hbc, hcd⟩ := hT hdT b hbd
    exact ⟨c, hc, hbc, hcd.trans_le (ha.1 hdT)⟩
  · intro a
    have hstep (x : A) : ∃ y ∈ S, x < y := by
      obtain ⟨z, hz⟩ := exists_gt x
      obtain ⟨y, hy, hzy⟩ := hS z
      exact ⟨y, hy, hz.trans_le hzy⟩
    choose f hf using hstep
    let g : ℕ → A := Nat.rec a fun _ x ↦ f x
    have hbdd : BddAbove (range g) := by
      refine .of_not_isCofinal fun h ↦ (cof_le h).not_gt (hA.trans_le' ?_)
      simpa using (mk_range_le_lift (f := g))
    obtain ⟨b, hb, hbmin⟩ := wellFounded_lt.has_min (upperBounds (range g)) hbdd
    have hlub : IsLUB (range g) b := ⟨hb, fun _ hx ↦ le_of_not_gt (hbmin _ hx)⟩
    refine ⟨b, ?_, hlub.1 ⟨0, rfl⟩⟩
    intro x hx
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_isLUB_iff hlub).1 hx
    refine ⟨g (n + 1), (hf (g n)).1, hn.trans (hf (g n)).2, ?_⟩
    exact (hf (g (n + 1))).2.trans_le (hlub.1 ⟨n + 2, rfl⟩)

private theorem uncountable_Iio {o : Ordinal.{u}} (ho : ℵ₀ < o.cof) :
    ℵ₀ < Order.cof (Iio o) := by
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof]
  simpa only [Cardinal.lift_aleph0] using
    (Cardinal.lift_lt.2 ho : Cardinal.lift.{u + 1} ℵ₀ < Cardinal.lift.{u + 1} o.cof)

private def cut {a o : Ordinal.{u}} (h : a ≤ o) : Iio a → Iio o :=
  Set.inclusion (Iio_subset_Iio h)

private theorem cofinal_cut {a o : Ordinal.{u}} (hao : a ≤ o) {S : Set (Iio o)}
    (ha : ∀ b : Iio a, ∃ c ∈ S, cut hao b < c ∧ c.val < a) :
    IsCofinal (cut hao ⁻¹' S) := by
  intro b
  obtain ⟨c, hc, hbc, hca⟩ := ha b
  exact ⟨⟨c.val, hca⟩, hc, hbc.le⟩

private theorem club_smaller_cof (o : Ordinal.{u}) (ho : ℵ₀ < o.cof) :
    ∃ C : Set (Iio o), IsClub C ∧ ∀ b ∈ C, b.val.cof < o.cof := by
  classical
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := o) rfl
  letI := (Ordinal.aleph0_le_cof.1 ho.le).isSuccPrelimit.noMaxOrder_Iio
  refine ⟨accumulation (range f), club_accumulation (uncountable_Iio ho) hf.isCofinal_range, ?_⟩
  intro a ha
  let A := cut a.property.le ⁻¹' range f
  have hA : IsCofinal A := by
    apply cofinal_cut
    intro b
    exact ha (cut a.property.le b) b.property
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hf.isCofinal_range a
  have preimage_index (b : A) : ∃ i, f i = cut a.property.le b.val := b.property
  choose index hindex using preimage_index
  let g (b : A) : Iio j.val := ⟨(index b).val, by
    have hb : cut a.property.le b.val < a := b.val.property
    exact hf.strictMono.lt_iff_lt.1 ((hindex b) ▸ hb.trans_le hj)⟩
  have hg_inj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Set.inclusion_injective (Iio_subset_Iio a.property.le)
    have hxy : index x = index y := Subtype.ext
      (congrArg (fun i : Iio j.val ↦ i.val) h)
    exact (hindex x).symm.trans ((congrArg f hxy).trans (hindex y))
  have hle := (cof_le hA).trans (mk_le_of_injective hg_inj)
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, Cardinal.mk_Iio_ordinal, Cardinal.lift_le] at hle
  exact hle.trans_lt (Cardinal.lt_ord.1 j.property)

private theorem club_cut {a o : Ordinal.{u}} (hao : a ≤ o) {S : Set (Iio o)}
    (hS : IsClub S)
    (ha : ∀ b : Iio a, ∃ c ∈ S, cut hao b < c ∧ c.val < a) :
    IsClub (cut hao ⁻¹' S) := by
  refine ⟨?_, cofinal_cut hao ha⟩
  intro T hT hn _ b hb
  refine hS.isLUB_mem (t := cut hao '' T) ?_ (hn.image _) ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact hT hc
  · constructor
    · rintro _ ⟨c, hc, rfl⟩
      exact hb.1 hc
    · intro d hd
      show b.val ≤ d.val
      by_cases hda : d.val < a
      · exact hb.2 (show (⟨d.val, hda⟩ : Iio a) ∈ upperBounds T from
          fun c hc ↦ hd ⟨c, hc, rfl⟩)
      · exact b.property.le.trans (le_of_not_gt hda)

private theorem trace_mono_on_club {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκω : ℵ₀ < κ) {S T C : Set (Iio κ.ord)} (hC : IsClub C) (hST : S ∩ C ⊆ T) :
    ∃ D : Set (Iio κ.ord), IsClub D ∧ trace κ S ∩ D ⊆ trace κ T := by
  have hκcof : ℵ₀ < κ.ord.cof := by simpa only [hκ.cof_ord] using hκω
  letI := (isSuccLimit_ord hκω.le).isSuccPrelimit.noMaxOrder_Iio
  refine ⟨accumulation C, club_accumulation (uncountable_Iio hκcof) hC.isCofinal, ?_⟩
  rintro a ⟨ha, haC⟩
  refine ⟨ha.1, ?_⟩
  intro E hE
  have hcut : IsClub (cut a.property.le ⁻¹' C) := by
    apply club_cut _ hC
    intro b
    exact haC (cut a.property.le b) b.property
  obtain ⟨b, hbS, hbE, hbC⟩ :=
    ha.2 (hE.inter (uncountable_Iio ha.1).ne' hcut)
  exact ⟨b, hST ⟨hbS, hbC⟩, hbE⟩

private theorem club_tail {A : Type*} [LinearOrder A] (x : A) : IsClub (Ici x) :=
  ⟨(isUpperSet_Ici x).dirSupClosed, fun y ↦ ⟨max x y, le_max_left _ _, le_max_right _ _⟩⟩

private def fullCofinality (κ : Cardinal.{u}) : Set (Iio κ.ord) :=
  {a | a.val ≤ a.val.cof.ord}

private theorem trace_fullCofinality (κ : Cardinal.{u}) :
    trace κ (fullCofinality κ) ⊆ fullCofinality κ := by
  intro a ha
  change a.val ≤ a.val.cof.ord
  by_contra! hlt
  obtain ⟨D, hD, hsmall⟩ := club_smaller_cof a.val ha.1
  let x : Iio a.val := ⟨a.val.cof.ord, hlt⟩
  obtain ⟨b, hb, hbD, hbx⟩ := ha.2
    (hD.inter (uncountable_Iio ha.1).ne' (club_tail x))
  have hle : a.val.cof.ord ≤ b.val := hbx
  have hb' : b.val ≤ b.val.cof.ord := hb
  exact (hsmall b hbD).not_ge (Cardinal.ord_le_ord.1 (hle.trans hb'))

private theorem stage_zero (κ : Cardinal.{u}) :
    mahloStage κ 0 = {a | IsSuccLimit a.val} := by
  simp only [mahloStage, Ordinal.limitRecOn_zero]

private theorem stage_add_one (κ : Cardinal.{u}) (η : Ordinal.{u}) :
    mahloStage κ (η + 1) = trace κ (mahloStage κ η) := by
  simp only [mahloStage, Ordinal.limitRecOn_add_one]

private theorem stage_limit (κ : Cardinal.{u}) {η : Ordinal.{u}} (hη : IsSuccLimit η) :
    mahloStage κ η = limitStage κ η (fun β _ ↦ mahloStage κ β) := by
  unfold mahloStage
  exact Ordinal.limitRecOn_limit _ _ _ _ hη

private theorem stage_isSuccLimit {κ : Cardinal.{u}} {η : Ordinal.{u}}
    {a : Iio κ.ord} (ha : a ∈ mahloStage κ η) : IsSuccLimit a.val := by
  cases η using Ordinal.limitRecOn with
  | zero =>
    rwa [stage_zero] at ha
  | add_one η =>
    rw [stage_add_one] at ha
    exact Ordinal.aleph0_le_cof.1 ha.1.le
  | limit η hη =>
    rw [stage_limit κ hη] at ha
    exact ha.1

private theorem stage_le_cof (κ : Cardinal.{u}) (η : Ordinal.{u}) :
    η < κ.ord → ∀ a ∈ mahloStage κ η, η ≤ a.val.cof.ord := by
  induction η using Ordinal.limitRecOn with
  | zero =>
    intro _ a _
    exact zero_le
  | add_one η ih =>
    intro hη a ha
    rw [stage_add_one] at ha
    obtain ⟨D, hD, hsmall⟩ := club_smaller_cof a.val ha.1
    obtain ⟨b, hb, hbD⟩ := ha.2 hD
    have hηb := ih ((lt_add_one η).trans hη) (cut a.property.le b) hb
    exact add_one_le_iff.2 (hηb.trans_lt (Cardinal.ord_lt_ord.2 (hsmall b hbD)))
  | limit η hlim ih =>
    intro hη a ha
    rw [stage_limit κ hlim] at ha
    simp only [limitStage, hη, if_pos, mem_inter_iff, mem_setOf_eq] at ha
    by_contra! hlt
    have hb : a.val.cof.ord + 1 < η := hlim.add_one_lt hlt
    exact (lt_add_one _).not_ge (ih _ hb (hb.trans hη) a (ha.2 _ hb))

private theorem stage_at_cardinal {κ : Cardinal.{u}} (hκω : ℵ₀ < κ) :
    mahloStage κ κ.ord ⊆ fullCofinality κ := by
  intro a ha
  rw [stage_limit κ (isSuccLimit_ord hκω.le)] at ha
  simp only [limitStage, lt_self_iff_false, if_false, if_true, mem_inter_iff, mem_setOf_eq] at ha
  change a.val ≤ a.val.cof.ord
  by_contra! hlt
  have hb : a.val.cof.ord + 1 < a.val := ha.1.add_one_lt hlt
  have hbκ := hb.trans a.property
  exact (lt_add_one _).not_ge (stage_le_cof κ _ hbκ a (ha.2 _ hbκ hb))

private theorem stage_on_club {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκω : ℵ₀ < κ)
    (η : Ordinal.{u}) : κ.ord ≤ η → η < (succ κ).ord →
    ∃ C : Set (Iio κ.ord), IsClub C ∧ mahloStage κ η ∩ C ⊆ fullCofinality κ := by
  classical
  have hκlim := isSuccLimit_ord hκω.le
  induction η using Ordinal.limitRecOn with
  | zero =>
    intro h _
    exact (hκ.ord_pos.not_ge h).elim
  | add_one η ih =>
    intro hη hη'
    have hη₀ : κ.ord ≤ η :=
      le_of_not_gt fun h ↦ (hκlim.add_one_lt h).not_ge hη
    obtain ⟨C, hC, hsub⟩ := ih hη₀ ((lt_add_one η).trans hη')
    obtain ⟨D, hD, htrace⟩ := trace_mono_on_club hκ hκω hC hsub
    refine ⟨D, hD, ?_⟩
    rw [stage_add_one]
    exact htrace.trans (trace_fullCofinality κ)
  | limit η hlim ih =>
    intro hη hη'
    by_cases heq : η = κ.ord
    · subst η
      exact ⟨univ, IsClub.univ, inter_subset_left.trans (stage_at_cardinal hκω)⟩
    · have hlt := lt_of_le_of_ne hη (fun he ↦ heq he.symm)
      have he : Nonempty (Iio η ↪ Iio κ.ord) := by
        apply (Cardinal.le_def _ _).1
        simpa only [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_le] using
          (Cardinal.card_le_iff.2 hη')
      let k : Iio η := ⟨κ.ord, hlt⟩
      let e := Classical.choice he
      let x : Iio κ.ord := ⟨(e k).val + 1, hκlim.add_one_lt (e k).property⟩
      refine ⟨Ici x, club_tail x, ?_⟩
      rintro a ⟨ha, hxa⟩
      rw [stage_limit κ hlim] at ha
      simp only [limitStage, not_lt_of_ge hη, if_false, heq, dif_pos he,
        mem_inter_iff, mem_setOf_eq] at ha
      have hex : e k < x := lt_add_one (e k).val
      exact stage_at_cardinal hκω (ha.2 k (hex.trans_le hxa))

theorem OMA.solution : type_of% @OMA.S_mo_428942.main := by
  intro κ hκ hκω ν hν hν'
  obtain ⟨C, hC, hsub⟩ := stage_on_club hκ hκω ν hν hν'
  refine ⟨C, hC, ?_⟩
  intro a ha
  have heq : a.val = a.val.cof.ord := (hsub ha).antisymm (Ordinal.ord_cof_le a.val)
  have hc : a.val.card = a.val.cof := by
    rw [congrArg Ordinal.card heq, Cardinal.card_ord]
  exact ⟨hc ▸ heq, hc ▸ Cardinal.isRegular_cof (stage_isSuccLimit ha.1)⟩
