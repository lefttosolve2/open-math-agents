import OMAStatements.S_mo_472522

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_472522.main := by
  intro X _ _ orbit Y hY hfixed A B
  dsimp only
  have fixedLimit (a : Y) :
      Tendsto (fun t => orbit t a.val) (𝓝[≠] (0 : ℂ)) (𝓝 a.val) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ))
      (s := ({0} : Set ℂ)ᶜ)] with t ht
    exact (hfixed a.val a.property t (by simpa using ht)).symm
  have memPlus (C : Set Y) (a : Y) :
      a.val ∈ OMA.S_mo_472522.plus orbit (Subtype.val '' C) ↔ a ∈ C := by
    constructor
    · rintro ⟨y, ⟨b, hb, rfl⟩, hlim⟩
      have hab : a.val = b.val := tendsto_nhds_unique (fixedLimit a) hlim
      exact (Subtype.ext hab).symm ▸ hb
    · intro ha
      exact ⟨a.val, ⟨a, ha, rfl⟩, fixedLimit a⟩
  have split_iff :
      (OMA.S_mo_472522.plus orbit Y =
          OMA.S_mo_472522.plus orbit (Subtype.val '' A) ∪
          OMA.S_mo_472522.plus orbit (Subtype.val '' B) ∧
        Disjoint (OMA.S_mo_472522.plus orbit (Subtype.val '' A))
          (OMA.S_mo_472522.plus orbit (Subtype.val '' B))) ↔
      A ∪ B = univ ∧ Disjoint A B := by
    constructor
    · rintro ⟨hcover, hdisj⟩
      constructor
      · ext a
        simp only [mem_univ, iff_true]
        have ha : a.val ∈ OMA.S_mo_472522.plus orbit Y :=
          ⟨a.val, a.property, fixedLimit a⟩
        rw [hcover] at ha
        rcases ha with ha | ha
        · exact Or.inl ((memPlus A a).mp ha)
        · exact Or.inr ((memPlus B a).mp ha)
      · exact disjoint_left.2 fun a ha hb =>
          disjoint_left.1 hdisj ((memPlus A a).mpr ha) ((memPlus B a).mpr hb)
    · rintro ⟨hcover, hdisj⟩
      constructor
      · ext x
        constructor
        · rintro ⟨y, hy, hlim⟩
          let a : Y := ⟨y, hy⟩
          have ha : a ∈ A ∪ B := by rw [hcover]; exact mem_univ a
          rcases ha with ha | ha
          · exact Or.inl ⟨y, ⟨a, ha, rfl⟩, hlim⟩
          · exact Or.inr ⟨y, ⟨a, ha, rfl⟩, hlim⟩
        · rintro (⟨y, ⟨a, _, rfl⟩, hlim⟩ | ⟨y, ⟨a, _, rfl⟩, hlim⟩) <;>
            exact ⟨a.val, a.property, hlim⟩
      · apply disjoint_left.2
        rintro x ⟨y, ⟨a, ha, rfl⟩, hlimA⟩ ⟨z, ⟨b, hb, rfl⟩, hlimB⟩
        have hab : a = b := Subtype.ext (tendsto_nhds_unique hlimA hlimB)
        exact disjoint_left.1 hdisj ha (hab.symm ▸ hb)
  refine ⟨split_iff, ?_⟩
  intro hA hB hneA hneB hs
  obtain ⟨hcover, hdisj⟩ := split_iff.mp hs
  haveI : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hY
  have hcompl : Bᶜ = A := by
    ext a
    constructor
    · intro hab
      have ha : a ∈ A ∪ B := by rw [hcover]; exact mem_univ a
      exact ha.resolve_right hab
    · exact fun ha hb => disjoint_left.1 hdisj ha hb
  have hopen : IsOpen A := hcompl ▸ hB.isOpen_compl
  have hall : A = univ := IsClopen.eq_univ ⟨hA, hopen⟩ hneA
  obtain ⟨b, hb⟩ := hneB
  exact disjoint_left.1 hdisj (hall.symm ▸ mem_univ b) hb
