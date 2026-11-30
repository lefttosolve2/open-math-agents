import OMAStatements.S_mo_352607

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_352607.main := by
  classical
  intro J _ hJ common F _
  have enlarge {i k : J} (s : i ⟶ k) (r : k ⟶ i) (h : s ≫ r = 𝟙 i)
      (x : (F.obj (op i)).obj i) :
      ∃ y : (F.obj (op k)).obj k, coend.ι F k y = coend.ι F i x := by
    have hr : (F.map r.op).app i ≫ (F.map s.op).app i = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← F.map_comp, ← op_comp, h]
      simp
    refine ⟨(F.obj (op k)).map s ((F.map r.op).app i x), ?_⟩
    change (((F.map r.op).app i ≫ (F.obj (op k)).map s ≫ coend.ι F k) x) = _
    rw [← coend.condition, ← Category.assoc, hr, Category.id_comp]
  let H : AddSubgroup ↥(coend F) :=
    { carrier := {x | ∃ (i : J) (y : (F.obj (op i)).obj i), coend.ι F i y = x}
      zero_mem' := ⟨Classical.choice hJ, 0, by simp⟩
      add_mem' := by
        rintro a b ⟨i, x, rfl⟩ ⟨j, y, rfl⟩
        obtain ⟨k, ⟨si, ri, hi⟩, ⟨sj, rj, hj⟩⟩ := common i j
        obtain ⟨x', hx⟩ := enlarge si ri hi x
        obtain ⟨y', hy⟩ := enlarge sj rj hj y
        exact ⟨k, x' + y', by simp [hx, hy]⟩
      neg_mem' := by
        rintro a ⟨i, x, rfl⟩
        exact ⟨i, -x, by simp⟩ }
  let inc : AddCommGrpCat.of H ⟶ coend F := AddCommGrpCat.ofHom H.subtype
  let into (i : J) : (F.obj (op i)).obj i ⟶ AddCommGrpCat.of H :=
    AddCommGrpCat.ofHom ((coend.ι F i).hom.codRestrict H fun y => ⟨i, y, rfl⟩)
  have dinatural ⦃i j : J⦄ (g : i ⟶ j) :
      (F.map g.op).app i ≫ into i = (F.obj (op j)).map g ≫ into j := by
    ext x
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (coend.condition F g)) x
  let lift := coend.desc into dinatural
  have hl : lift ≫ inc = 𝟙 (coend F) := by
    apply coend.hom_ext
    intro i
    rw [coend.ι_desc_assoc, Category.comp_id]
    rfl
  intro x
  have hx : inc (lift x) = x :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hl) x
  exact hx ▸ (lift x).property
