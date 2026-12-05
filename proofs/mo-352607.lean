import OMAStatements.S_mo_352607

-- Problem: mo-352607
-- Credit: @akeybl (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_352607.main := by
  intro J _ hne hJ F _ x
  have hcond : ∀ {i k : J} (s : i ⟶ k) (r : k ⟶ i), s ≫ r = 𝟙 i →
      ∀ y : (F.obj (op i)).obj i, ∃ w : (F.obj (op k)).obj k,
        coend.ι F k w = coend.ι F i y := by
    intro i k s r hsr y
    refine ⟨(F.obj (op k)).map s ((F.map r.op).app i y), ?_⟩
    have h1 := ConcreteCategory.congr_hom (coend.condition F s) ((F.map r.op).app i y)
    have h3 : F.map r.op ≫ F.map s.op = 𝟙 _ := by
      rw [← F.map_comp, ← op_comp, hsr, op_id, F.map_id]
    have h4 := ConcreteCategory.congr_hom (NatTrans.congr_app h3 i) y
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h4
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h4] at h1
    exact h1.symm
  let H : AddSubgroup ↥(coend F) :=
    { carrier := {x | ∃ (j : J) (y : (F.obj (op j)).obj j), coend.ι F j y = x}
      zero_mem' := by
        obtain ⟨j⟩ := hne
        exact ⟨j, 0, map_zero _⟩
      add_mem' := by
        rintro a b ⟨i, y, rfl⟩ ⟨j, y', rfl⟩
        obtain ⟨k, ⟨s, r, hsr⟩, ⟨s', r', hsr'⟩⟩ := hJ i j
        obtain ⟨w, hw⟩ := hcond s r hsr y
        obtain ⟨w', hw'⟩ := hcond s' r' hsr' y'
        exact ⟨k, w + w', by rw [map_add, hw, hw']⟩
      neg_mem' := by
        rintro a ⟨i, y, rfl⟩
        exact ⟨i, -y, map_neg _ _⟩ }
  have hq : (AddCommGrpCat.ofHom (QuotientAddGroup.mk' H) :
        coend F ⟶ AddCommGrpCat.of (↥(coend F) ⧸ H)) =
      AddCommGrpCat.ofHom (0 : ↥(coend F) →+ ↥(coend F) ⧸ H) := by
    apply coend.hom_ext
    intro j
    refine ConcreteCategory.hom_ext _ _ (fun y => ?_)
    change (QuotientAddGroup.mk' H) (coend.ι F j y) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨j, y, rfl⟩
  have hx : x ∈ H := by
    have h5 := ConcreteCategory.congr_hom hq x
    exact (QuotientAddGroup.eq_zero_iff x).mp h5
  exact hx
