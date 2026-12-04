import OMAStatements.S_mo_509327
open OMA.S_mo_509327

lemma oma_slice_countable (i : (Cardinal.aleph.{0} 1).ord.ToType) :
    Countable (Set.Iic i) := by
  have ht : Ordinal.type (fun a b : Set.Iio i => a < b) <
      (Cardinal.aleph.{0} 1).ord := by
    calc
      _ < Ordinal.type (fun a b : (Cardinal.aleph.{0} 1).ord.ToType => a < b) :=
        Ordinal.type_lt_iff.mpr ⟨Set.principalSegIio i⟩
      _ = _ := Ordinal.type_toType _
  have hi : (Set.Iio i).Countable := by
    apply Cardinal.mk_le_aleph0_iff.mp
    have hc := Cardinal.lt_ord.mp ht
    rw [Ordinal.card_type] at hc
    apply Order.lt_succ_iff.mp
    calc
      _ < Cardinal.aleph 1 := hc
      _ = _ := Cardinal.succ_aleph0.symm
  change (Set.Iic i).Countable
  apply (hi.insert i).mono
  intro j hj
  change j ≤ i at hj
  rcases lt_or_eq_of_le hj with hj | rfl
  · exact Set.mem_insert_of_mem _ hj
  · exact Set.mem_insert _ _

theorem OMA.solution : type_of% @OMA.S_mo_509327.main := by
  classical
  intro α hα
  let A := α.ToType
  let B := (Cardinal.aleph.{0} 1).ord.ToType
  have ha : Cardinal.mk A ≤ Cardinal.aleph.{0} 1 := by
    have hc := Cardinal.lt_ord.mp hα
    rw [← Ordinal.type_toType α, Ordinal.card_type] at hc
    have hs : Order.succ (Cardinal.aleph.{0} 1) = Cardinal.aleph.{0} 2 := by
      rw [Cardinal.succ_aleph]
      norm_num
    exact Order.lt_succ_iff.mp (hs.symm ▸ hc)
  have hb : Cardinal.mk B = Cardinal.aleph.{0} 1 := Cardinal.mk_ord_toType _
  obtain ⟨f⟩ := (Cardinal.le_def A B).mp (by rwa [hb])
  obtain ⟨x⟩ := (Cardinal.le_def B ℝ).mp
    (by rw [hb, Cardinal.mk_real]; exact Cardinal.aleph_one_le_continuum)
  let y (i : B) : {a : A // f a ≤ i} ↪o ℝ := by
    letI : Countable (Set.Iic i) := oma_slice_countable i
    letI : Countable {a : A // f a ≤ i} :=
      Function.Injective.countable (f := fun a => (⟨f a.1, a.2⟩ : Set.Iic i))
        (fun a b h => Subtype.ext (f.injective (congrArg Subtype.val h)))
    exact Classical.choice (Order.embedding_from_countable_to_dense _ _)
  let C (a : A) : Set (ℝ × ℝ) :=
    {p | ∃ (i : B) (hi : f a ≤ i), p = (x i, y i ⟨a, hi⟩)}
  have point (a : A) (i : B) (hi : f a ≤ i) :
      (x i, y i ⟨a, hi⟩) ∈ C a := ⟨i, hi, rfl⟩
  have proj (a : A) : Prod.fst '' C a = x '' Set.Ici (f a) := by
    ext z
    constructor
    · rintro ⟨p, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, point a i hi, rfl⟩
  have uniform (a : A) : IsCurve (C a) := by
    rintro z u v ⟨i, hi, hp⟩ ⟨j, hj, hq⟩
    have hij := x.injective ((congrArg Prod.fst hp).symm.trans (congrArg Prod.fst hq))
    subst j
    exact (congrArg Prod.snd hp).trans (congrArg Prod.snd hq).symm
  have ordered (a b : A) : CurveLt (C a) (C b) ↔ a < b := by
    let i := max (f a) (f b)
    have hia : f a ≤ i := le_max_left _ _
    have hib : f b ≤ i := le_max_right _ _
    constructor
    · intro h
      exact (y i).lt_iff_lt.mp (h.2 _ _ _ (point a i hia) (point b i hib))
    · intro hab
      constructor
      · rw [proj a, proj b]
        exact ⟨x i, ⟨i, hia, rfl⟩, ⟨i, hib, rfl⟩⟩
      · rintro z u v ⟨j, hj, hp⟩ ⟨k, hk, hq⟩
        have hjk := x.injective ((congrArg Prod.fst hp).symm.trans (congrArg Prod.fst hq))
        subst k
        have hu : u = y j ⟨a, hj⟩ := congrArg Prod.snd hp
        have hv : v = y j ⟨b, hk⟩ := congrArg Prod.snd hq
        rw [hu, hv]
        exact (y j).strictMono (show (⟨a, hj⟩ : {a : A // f a ≤ j}) < ⟨b, hk⟩ from hab)
  have hC : Function.Injective C := by
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · have hlt := (ordered a b).mpr h
      rw [← hab] at hlt
      exact (lt_irrefl a ((ordered a a).mp hlt)).elim
    · exact h
    · have hlt := (ordered b a).mpr h
      rw [← hab] at hlt
      exact (lt_irrefl a ((ordered a a).mp hlt)).elim
  refine ⟨Set.range C, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact uniform a
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [proj a, proj b]
    rcases le_total (f a) (f b) with h | h
    · exact Or.inr (Set.image_mono fun _ hi => h.trans hi)
    · exact Or.inl (Set.image_mono fun _ hi => h.trans hi)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rcases lt_or_gt_of_ne (fun he : a = b => h (congrArg C he)) with hab | hba
    · exact Or.inl ((ordered a b).mpr hab)
    · exact Or.inr ((ordered b a).mpr hba)
  · let e : (fun a b : A => a < b) ≃r
        (fun a b : Set.range C => CurveLt a.1 b.1) :=
      { Equiv.ofInjective C hC with map_rel_iff' := ordered _ _ }
    let hwo := e.symm.toRelEmbedding.isWellOrder
    have htype := (@Ordinal.type_eq (Set.range C) A _ (fun a b => a < b)
      hwo inferInstance).mpr ⟨e.symm⟩
    exact ⟨hwo, htype.trans (Ordinal.type_toType α)⟩
