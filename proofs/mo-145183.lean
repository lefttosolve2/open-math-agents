import OMAStatements.S_mo_145183

open OMA.S_mo_145183

private theorem push_basis {A B : Type*} (image : A → Option B) (degree : A → ℕ)
    (hdegree : ∀ a b, image a = some b → degree a = 1) (a : A) :
    push image degree (basis a) = (image a).elim 0 basis := by
  cases h : image a with
  | none => simp [basis, push, h]
  | some b => simp [basis, push, h, hdegree a b h]

private theorem geometric_eq_ker {A B : Type*} (image : A → Option B) (degree : A → ℕ)
    (hdegree : ∀ a b, image a = some b → degree a = 1) :
    geometric image = (push image degree).ker := by
  classical
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, a', b, ha, ha', rfl⟩)
    · simp [AddMonoidHom.mem_ker, push_basis image degree hdegree, ha]
    · simp [AddMonoidHom.mem_ker, push_basis image degree hdegree, ha, ha']
  · let q := QuotientAddGroup.mk' (geometric image)
    let liftBasis (b : B) : ℤ →+ Cycles A ⧸ geometric image :=
      if h : ∃ a, image a = some b then q.comp (Finsupp.singleAddHom h.choose) else 0
    let liftCycles := Finsupp.liftAddHom liftBasis
    have hcomp : liftCycles.comp (push image degree) = q := by
      apply Finsupp.addHom_ext'
      intro a
      apply AddMonoidHom.ext_int
      change liftCycles (push image degree (basis a)) = q (basis a)
      rw [push_basis image degree hdegree]
      cases ha : image a with
      | none =>
        change liftCycles 0 = q (basis a)
        rw [map_zero, eq_comm]
        exact (QuotientAddGroup.eq_zero_iff _).mpr
          (AddSubgroup.subset_closure (Or.inl ⟨a, ha, rfl⟩))
      | some b =>
        have hb : ∃ a', image a' = some b := ⟨a, ha⟩
        change Finsupp.liftAddHom liftBasis (Finsupp.single b 1) = q (basis a)
        rw [Finsupp.liftAddHom_apply_single]
        simp only [liftBasis, dif_pos hb]
        exact QuotientAddGroup.eq_iff_sub_mem.mpr
          (AddSubgroup.subset_closure (Or.inr ⟨hb.choose, a, b, hb.choose_spec, ha, rfl⟩))
    intro x hx
    apply (QuotientAddGroup.eq_zero_iff x).mp
    change q x = 0
    rw [← DFunLike.congr_fun hcomp x]
    change liftCycles (push image degree x) = 0
    rw [AddMonoidHom.mem_ker.mp hx, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_145183.main := by
  intro A B U V image degree divUp divDown compat p R S q F
  have hR : R ≤ S.comap p := AddSubgroup.map_le_iff_le_comap.mp compat
  have hker : F.ker = (S.comap p).map q := by
    have hcomap : F.ker.comap q = S.comap p := by
      rw [AddMonoidHom.comap_ker]
      change ((QuotientAddGroup.mk' S).comp p).ker = S.comap p
      rw [← AddMonoidHom.comap_ker, QuotientAddGroup.ker_mk']
    rw [← hcomap, AddSubgroup.map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective R)]
  have hcriterion : F.ker = p.ker.map q ↔ S ⊓ p.range = R.map p := by
    rw [hker, AddSubgroup.map_eq_map_iff]
    change S.comap p ⊔ (QuotientAddGroup.mk' R).ker =
      p.ker ⊔ (QuotientAddGroup.mk' R).ker ↔ _
    rw [QuotientAddGroup.ker_mk', sup_eq_left.mpr hR]
    constructor
    · intro h
      rw [inf_comm S, ← AddSubgroup.map_comap_eq, h, AddSubgroup.map_sup,
        AddSubgroup.map_ker_self, bot_sup_eq]
    · intro h
      rw [sup_comm p.ker, ← AddSubgroup.comap_map_eq, ← h, AddSubgroup.comap_inf,
        AddMonoidHom.comap_range_self, inf_top_eq]
  have hgeometric (hdegree : ∀ a b, image a = some b → degree a = 1)
      (hlift : ∀ v, ∃ u, p (divUp u) = divDown v) : F.ker = (geometric image).map q := by
    have hS : S = R.map p := by
      refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) compat
      rintro _ ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := hlift v
      exact ⟨divUp u, AddSubgroup.subset_closure (Set.mem_range_self u), hu⟩
    rw [geometric_eq_ker image degree hdegree]
    apply hcriterion.mpr
    rw [hS]
    exact inf_eq_left.mpr (AddSubgroup.map_le_range p R)
  refine ⟨hker, hcriterion, hgeometric, ?_⟩
  rintro ⟨e, he⟩ hlift
  have hdegree (a : A) (b : B) (_ : image a = some b) : degree a = 1 := (he a).2
  have hgeom : geometric image = ⊥ := by
    refine eq_bot_iff.mpr ((AddSubgroup.closure_le _).mpr ?_)
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, a', b, ha, ha', rfl⟩)
    · simp [(he a).1] at ha
    · have h : a = a' := e.injective (Option.some.inj <|
        (he a).1.symm.trans (ha.trans (ha'.symm.trans (he a').1)))
      simp [h]
  exact F.ker_eq_bot_iff.mp (by rw [hgeometric hdegree hlift, hgeom, AddSubgroup.map_bot])
