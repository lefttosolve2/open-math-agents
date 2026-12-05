import OMAStatements.S_mo_31732

namespace OMA.P_mo_31732

open OMA.S_mo_31732 CategoryTheory

theorem solution : type_of% @OMA.S_mo_31732.main := by
  intro M H _ _ A B hAB hcov
  let chooseObj : M → Obj A := fun p =>
    ⟨⟨(hcov p).choose, (hcov p).choose_spec.1⟩, ⟨p, (hcov p).choose_spec.2⟩⟩
  have hpoint_choose : ∀ p : M, point (chooseObj p) = p := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · let inv : Discrete M ⥤ Obj A :=
      { obj := fun p => chooseObj p.as
        map := fun f => ⟨Discrete.eq_of_hom f⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let e : Obj A ≌ Discrete M :=
      { functor := projection A
        inverse := inv
        unitIso := NatIso.ofComponents
          (fun x => { hom := ⟨rfl⟩, inv := ⟨rfl⟩, hom_inv_id := rfl, inv_hom_id := rfl })
          (fun _ => rfl)
        counitIso := NatIso.ofComponents
          (fun p => Iso.refl p)
          (fun _ => Subsingleton.elim _ _)
        functor_unitIso_comp := fun _ => Subsingleton.elim _ _ }
    exact e.isEquivalence_functor
  · let inv : Obj B ⥤ Obj A :=
      { obj := fun y => chooseObj (point y)
        map := fun f => ⟨f.down⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let e : Obj A ≌ Obj B :=
      { functor := enlarge hAB
        inverse := inv
        unitIso := NatIso.ofComponents
          (fun x => { hom := ⟨rfl⟩, inv := ⟨rfl⟩, hom_inv_id := rfl, inv_hom_id := rfl })
          (fun _ => rfl)
        counitIso := NatIso.ofComponents
          (fun y => { hom := ⟨rfl⟩, inv := ⟨rfl⟩, hom_inv_id := rfl, inv_hom_id := rfl })
          (fun _ => rfl)
        functor_unitIso_comp := fun _ => Subsingleton.elim _ _ }
    exact e.isEquivalence_functor
  · rw [Topology.isQuotientMap_iff]
    refine ⟨?_, ?_⟩
    · rw [Topology.isCoinducing_iff]
      intro s
      constructor
      · intro hs
        have hpart : s = ⋃ e : A, (Subtype.val : e.val.source → M) ''
            ((Subtype.val : e.val.source → M) ⁻¹' s) := by
          ext p
          simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Subtype.exists,
            exists_and_right, exists_eq_right]
          constructor
          · intro hp
            obtain ⟨e, heA, hpe⟩ := hcov p
            exact ⟨e, heA, hpe, hp⟩
          · rintro ⟨_, _, _, hp⟩
            exact hp
        rw [hpart]
        refine isOpen_iUnion fun e => ?_
        have hopen_e : IsOpen ((Subtype.val : e.val.source → M) ⁻¹' s) :=
          isOpen_sigma_iff.mp hs e
        exact e.val.open_source.isOpenMap_subtype_val _ hopen_e
      · intro hs
        have hcont : Continuous (point (A := A)) :=
          continuous_sigma_iff.mpr fun _ => continuous_subtype_val
        exact hs.preimage hcont
    · intro p
      exact ⟨chooseObj p, hpoint_choose p⟩

end OMA.P_mo_31732

theorem OMA.solution : type_of% @OMA.S_mo_31732.main :=
  OMA.P_mo_31732.solution
