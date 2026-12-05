import OMAStatements.S_mo_95452

-- Problem: Uniqueness of f-localization
-- Upstream: formal-conjectures statements/mo-95452.lean:0 (declaration OMA.S_mo_95452.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_95452.main := by
  intro C _ localF L F i j hL lL lF hF
  have ni : ∀ {X Y : C} (a : X ⟶ Y), a ≫ i.app Y = i.app X ≫ L.map a := fun a => i.naturality a
  have nj : ∀ {X Y : C} (a : X ⟶ Y), a ≫ j.app Y = j.app X ≫ F.map a := fun a => j.naturality a
  choose tt htt using fun X => (hL X (F.obj X) (lF X)).2 (j.app X)
  have htt' : ∀ X, i.app X ≫ tt X = j.app X := htt
  let t : L ⟶ F :=
    { app := tt
      naturality := by
        intro X Y a
        apply (hL X (F.obj Y) (lF Y)).1
        show i.app X ≫ L.map a ≫ tt Y = i.app X ≫ tt X ≫ F.map a
        rw [← Category.assoc, ← ni, Category.assoc, htt', ← Category.assoc, htt', nj]
        rfl }
  refine ⟨⟨t, htt', ?_⟩, fun X => (i.naturality (j.app X)).symm, ?_, ?_⟩
  · intro t' ht'
    ext X
    apply (hL X (F.obj X) (lF X)).1
    show i.app X ≫ t'.app X = i.app X ≫ tt X
    rw [ht', htt']
  · intro X
    obtain ⟨r, hr⟩ := (hL (F.obj X) (F.obj X) (lF X)).2 (𝟙 _)
    have hr' : i.app (F.obj X) ≫ r = 𝟙 _ := hr
    refine ⟨⟨r, hr', ?_⟩⟩
    apply (hL (F.obj X) (L.obj (F.obj X)) (lL _)).1
    show i.app (F.obj X) ≫ r ≫ i.app (F.obj X) = i.app (F.obj X) ≫ 𝟙 _
    rw [← Category.assoc, hr', Category.id_comp, Category.comp_id]
  · intro X Y a ha
    obtain ⟨m, hm⟩ := (ha (F.obj X) (lF X)).2 (j.app X)
    have hm' : a ≫ m = j.app X := hm
    obtain ⟨b, hb⟩ := (hF Y X).2 m
    have hb' : j.app Y ≫ b = m := hb
    have h1 : F.map a ≫ b = 𝟙 _ := by
      apply (hF X X).1
      show j.app X ≫ F.map a ≫ b = j.app X ≫ 𝟙 _
      rw [← Category.assoc, ← nj, Category.assoc, hb', hm', Category.comp_id]
    have h2 : m ≫ F.map a = j.app Y := by
      apply (ha (F.obj Y) (lF Y)).1
      show a ≫ m ≫ F.map a = a ≫ j.app Y
      rw [← Category.assoc, hm', nj]
    have h3 : b ≫ F.map a = 𝟙 _ := by
      apply (hF Y Y).1
      show j.app Y ≫ b ≫ F.map a = j.app Y ≫ 𝟙 _
      rw [← Category.assoc, hb', h2, Category.comp_id]
    have : IsIso (F.map a) := ⟨⟨b, h1, h3⟩⟩
    infer_instance
