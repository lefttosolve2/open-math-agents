import OMAStatements.S_mo_509886

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  classical
  intro C _ _ _ rank rank_lt endo J _ _ F
  let : Nonempty J := IsSifted.nonempty
  obtain ⟨_, ⟨j₀, rfl⟩, maximal⟩ :=
    Set.exists_max_image (Set.range F.obj) rank (Set.toFinite _) (Set.range_nonempty F.obj)

  have apex_eq {k : J} (g : j₀ ⟶ k) : F.obj k = F.obj j₀ := by
    by_contra h
    exact (Nat.not_lt_of_ge (maximal (F.obj k) ⟨k, rfl⟩)) (rank_lt (F.map g) (Ne.symm h))

  have hom_eq {X Y : C} (h : X = Y) (f : X ⟶ Y) : f = eqToHom h := by
    subst Y
    exact endo X f

  let Cospan (j : J) := StructuredArrow (j, j₀) (Functor.diag J)
  have connected (j : J) : IsConnected (Cospan j) :=
    Functor.Final.out (F := Functor.diag J) (j, j₀)
  let cospan (j : J) : Cospan j := (connected j).is_nonempty.some
  let leg (j : J) (s : Cospan j) : F.obj j ⟶ F.obj j₀ :=
    F.map s.hom.1 ≫ eqToHom (apex_eq s.hom.2)

  -- Every cospan from j and j₀ gives the same leg into F.obj j₀.
  have leg_eq (j : J) (s t : Cospan j) : leg j s = leg j t := by
    let : IsConnected (Cospan j) := connected j
    refine constant_of_preserves_morphisms (leg j) ?_ s t
    intro a b f
    have w : a.hom.1 ≫ f.right = b.hom.1 :=
      congrArg Prod.fst (StructuredArrow.w f)
    change F.map a.hom.1 ≫ eqToHom (apex_eq a.hom.2) =
      F.map b.hom.1 ≫ eqToHom (apex_eq b.hom.2)
    rw [← w, F.map_comp, Category.assoc]
    exact congrArg (F.map a.hom.1 ≫ ·) (hom_eq (apex_eq a.hom.2) _).symm

  let c : Cocone F :=
    { pt := F.obj j₀
      ι :=
        { app := fun j => leg j (cospan j)
          naturality := by
            intro i j f
            let s := cospan j
            let t : Cospan i := StructuredArrow.mk (Y := s.right) (f ≫ s.hom.1, s.hom.2)
            calc
              _ = leg i t := by
                change F.map f ≫ (F.map s.hom.1 ≫ eqToHom (apex_eq s.hom.2)) =
                  F.map (f ≫ s.hom.1) ≫ eqToHom (apex_eq s.hom.2)
                rw [F.map_comp, Category.assoc]
              _ = leg i (cospan i) := leg_eq i t (cospan i)
              _ = _ := (Category.comp_id _).symm } }

  refine HasColimit.mk ⟨c, { desc := fun s => s.ι.app j₀, fac := ?_, uniq := ?_ }⟩
  · intro s j
    let t := cospan j
    change (F.map t.hom.1 ≫ eqToHom (apex_eq t.hom.2)) ≫ s.ι.app j₀ = s.ι.app j
    have back : eqToHom (apex_eq t.hom.2) ≫ F.map t.hom.2 = 𝟙 _ := endo _ _
    have transported : eqToHom (apex_eq t.hom.2) ≫ s.ι.app j₀ = s.ι.app t.right := by
      calc
        _ = eqToHom (apex_eq t.hom.2) ≫ (F.map t.hom.2 ≫ s.ι.app t.right) :=
          congrArg (eqToHom (apex_eq t.hom.2) ≫ ·) (s.w t.hom.2).symm
        _ = (eqToHom (apex_eq t.hom.2) ≫ F.map t.hom.2) ≫ s.ι.app t.right :=
          (Category.assoc _ _ _).symm
        _ = 𝟙 (F.obj t.right) ≫ s.ι.app t.right := congrArg (· ≫ s.ι.app t.right) back
        _ = _ := Category.id_comp _
    calc
      _ = F.map t.hom.1 ≫ (eqToHom (apex_eq t.hom.2) ≫ s.ι.app j₀) := Category.assoc _ _ _
      _ = F.map t.hom.1 ≫ s.ι.app t.right := congrArg (F.map t.hom.1 ≫ ·) transported
      _ = _ := s.w t.hom.1
  · intro s m hm
    have w := hm j₀
    change leg j₀ (cospan j₀) ≫ m = s.ι.app j₀ at w
    simpa only [endo _ (leg j₀ (cospan j₀)), Category.id_comp] using w
