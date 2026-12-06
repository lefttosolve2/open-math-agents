import OMAStatements.S_mo_295021

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_295021

namespace OMA.PointedCoconeTests

universe u v w

variable {C : Type u} [SmallCategory C]

private theorem nat_at {F G : C ⥤ Type u} (α : F ⟶ G)
    {a b : C} (f : a ⟶ b) (x : F.obj a) :
    α.app b (F.map f x) = G.map f (α.app a x) :=
  ConcreteCategory.congr_hom (α.naturality f) x

private inductive Candidate (F : C ⥤ Type u)
  | missing {c : C} (z : F.obj c)
  | collision {a b c : C} (p : a ⟶ c) (q : b ⟶ c)
      (x : F.obj a) (y : F.obj b) (h : F.map p x = F.map q y)

private def Candidate.map {F G : C ⥤ Type u} (α : F ⟶ G) : Candidate F → Candidate G
  | .missing z => .missing (α.app _ z)
  | .collision p q x y h =>
      .collision p q (α.app _ x) (α.app _ y) (by
        rw [← nat_at α p, ← nat_at α q, h])

@[simp] private theorem Candidate.map_id {F : C ⥤ Type u} (r : Candidate F) :
    r.map (𝟙 F) = r := by cases r <;> rfl

private theorem Candidate.map_comp {F G H : C ⥤ Type u} (α : F ⟶ G) (β : G ⟶ H)
    (r : Candidate F) : r.map (α ≫ β) = (r.map α).map β := by cases r <;> rfl

private theorem Candidate.has_element {F : C ⥤ Type u} (r : Candidate F) :
    ∃ c : C, Nonempty (F.obj c) := by
  cases r with
  | missing z => exact ⟨_, ⟨z⟩⟩
  | collision _ _ x _ _ => exact ⟨_, ⟨x⟩⟩

private def Good (Γ : Family.{u, v, w} C) {F : C ⥤ Type u} : Candidate F → Prop
  | .missing (c := c) z =>
      ∀ (K : Test.{u, v, w} C c), Selected Γ K →
        ∃ (i : K.J) (x : F.obj (K.diagram.obj i)), F.map (K.legs.app i) x = z
  | .collision (a := a) (b := b) (c := c) p q x y _ =>
      ∀ (K : Test.{u, v, w} C c) (_ : Selected Γ K) (i j : K.J)
        (hi : K.diagram.obj i = a) (hj : K.diagram.obj j = b),
        eqToHom hi.symm ≫ K.legs.app i = p →
        eqToHom hj.symm ≫ K.legs.app j = q →
        (K.diagram ⋙ F).ιColimitType i (F.map (eqToHom hi.symm) x) =
          (K.diagram ⋙ F).ιColimitType j (F.map (eqToHom hj.symm) y)

private theorem colimit_change {F G : C ⥤ Type u} (α : F ⟶ G)
    {c : C} (K : Test.{u, v, w} C c)
    (i j : K.J) (x : F.obj (K.diagram.obj i)) (y : F.obj (K.diagram.obj j))
    (h : (K.diagram ⋙ F).ιColimitType i x = (K.diagram ⋙ F).ιColimitType j y) :
    (K.diagram ⋙ G).ιColimitType i (α.app _ x) =
      (K.diagram ⋙ G).ιColimitType j (α.app _ y) := by
  let D := (K.diagram ⋙ G).coconeTypes.precompose
    (G := K.diagram ⋙ F) (fun k => α.app (K.diagram.obj k))
    (fun {_ _} f => funext fun z => nat_at α (K.diagram.map f) z)
  exact congrArg ((K.diagram ⋙ F).descColimitType D) h

private theorem good_map (Γ : Family.{u, v, w} C) {F G : C ⥤ Type u} (α : F ⟶ G)
    {r : Candidate F} (h : Good Γ r) : Good Γ (r.map α) := by
  cases r with
  | missing z =>
    intro K hk
    obtain ⟨j, y, hy⟩ := h K hk
    refine ⟨j, α.app _ y, ?_⟩
    rw [← nat_at α, hy]
    rfl
  | collision p q x y hm =>
    intro K hk i j hi hj hp hq
    have he := colimit_change α K i j _ _ (h K hk i j hi hj hp hq)
    rw [nat_at α, nat_at α] at he
    exact he

private theorem good_iff (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) :
    (∀ r : Candidate F, Good Γ r) ↔ PreservesFamily Γ F := by
  constructor
  · intro h c K hk
    apply (Types.isColimit_iff_coconeTypesIsColimit _).2
    let L := K.diagram ⋙ F
    let t := L.coconeTypesEquiv.symm (F.mapCocone K.cocone)
    change t.IsColimit
    refine ⟨⟨?_, t.descColimitType_surjective_iff.2 ?_⟩⟩
    · intro x y he
      obtain ⟨i, a, rfl⟩ := L.ιColimitType_jointly_surjective x
      obtain ⟨j, b, rfl⟩ := L.ιColimitType_jointly_surjective y
      have hm : F.map (K.legs.app i) a = F.map (K.legs.app j) b := he
      have hgood := h (Candidate.collision (K.legs.app i) (K.legs.app j) a b hm)
      have hrel := hgood K hk i j rfl rfl (by simp) (by simp)
      simpa using hrel
    · intro z
      exact h (.missing z) K hk
  · intro h r
    cases r with
    | missing z =>
      intro K hk
      exact ((Types.isColimit_iff_coconeTypesIsColimit _).1 (h _ K hk)).ι_jointly_surjective z
    | collision p q x y hm =>
      intro K hk i j hi hj hp hq
      have hcol := (Types.isColimit_iff_coconeTypesIsColimit _).1 (h _ K hk)
      have hp' : F.map (K.legs.app i) (F.map (eqToHom hi.symm) x) = F.map p x := by
        rw [← types_comp_apply, ← F.map_comp, hp]
      have hq' : F.map (K.legs.app j) (F.map (eqToHom hj.symm) y) = F.map q y := by
        rw [← types_comp_apply, ← F.map_comp, hq]
      apply hcol.bijective.1
      change F.map (K.legs.app i) (F.map (eqToHom hi.symm) x) =
        F.map (K.legs.app j) (F.map (eqToHom hj.symm) y)
      rw [hp', hq', hm]

private abbrev Decorations (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) :=
  Option {r : Candidate F // ¬ Good Γ r}

private noncomputable def decorateMap (Γ : Family.{u, v, w} C)
    {F G : C ⥤ Type u} (α : F ⟶ G) : Decorations Γ F → Decorations Γ G
  | none => none
  | some ⟨r, _⟩ => by
      classical
      exact if h : Good Γ (r.map α) then none else some ⟨r.map α, h⟩

private theorem decorate_id (Γ : Family.{u, v, w} C)
    {F : C ⥤ Type u} (z : Decorations Γ F) : decorateMap Γ (𝟙 F) z = z := by
  cases z with
  | none => rfl
  | some r =>
    obtain ⟨r, hr⟩ := r
    simp [decorateMap, hr]

private theorem decorate_comp (Γ : Family.{u, v, w} C)
    {F G H : C ⥤ Type u} (α : F ⟶ G) (β : G ⟶ H) (z : Decorations Γ F) :
    decorateMap Γ (α ≫ β) z = decorateMap Γ β (decorateMap Γ α z) := by
  classical
  cases z with
  | none => rfl
  | some r =>
    obtain ⟨r, hr⟩ := r
    by_cases hg : Good Γ (r.map α)
    · have hh : Good Γ (r.map (α ≫ β)) := by
        rw [Candidate.map_comp]
        exact good_map Γ β hg
      simp [decorateMap, hg, hh]
    · simp [decorateMap, hg, Candidate.map_comp]

private def decorated (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) : C ⥤ Type u where
  obj c := F.obj c × Decorations Γ F
  map f := ↾fun z => (F.map f z.1, z.2)
  map_id c := by
    apply ConcreteCategory.hom_ext _ _
    intro z
    exact Prod.ext (by simp) rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext _ _
    intro z
    exact Prod.ext (by simp) rfl

private noncomputable def detector (Γ : Family.{u, v, w} C) :
    (C ⥤ Type u) ⥤ (C ⥤ Type u) where
  obj F := decorated Γ F
  map α :=
    { app := fun c => ↾fun z => (α.app c z.1, decorateMap Γ α z.2)
      naturality := by
        intro c d f
        ext z
        exact Prod.ext (nat_at α f z.1) rfl }
  map_id F := by
    ext c z
    exact Prod.ext rfl (decorate_id Γ z.2)
  map_comp α β := by
    ext c z
    exact Prod.ext rfl (decorate_comp Γ α β z.2)

private noncomputable def point (Γ : Family.{u, v, w} C) :
    𝟭 (C ⥤ Type u) ⟶ detector Γ where
  app F :=
    { app c := ↾fun x => (x, none)
      naturality := by intros; rfl }
  naturality := by intros; rfl

private theorem fixed_iff (Γ : Family.{u, v, w} C) (F : C ⥤ Type u) :
    IsIso ((point Γ).app F) ↔ PreservesFamily Γ F := by
  rw [← good_iff]
  constructor
  · intro hi r
    by_contra hb
    obtain ⟨c, ⟨x⟩⟩ := r.has_element
    letI : IsIso ((point Γ).app F) := hi
    have hs := ((isIso_iff_bijective (((point Γ).app F).app c)).1 inferInstance).2
    obtain ⟨z, hz⟩ := hs (x, some ⟨r, hb⟩)
    have h : (none : Decorations Γ F) = some ⟨r, hb⟩ := congrArg Prod.snd hz
    cases h
  · intro h
    haveI (c : C) : IsIso (((point Γ).app F).app c) := by
      apply (isIso_iff_bijective _).2
      refine ⟨fun _ _ he => congrArg Prod.fst he, ?_⟩
      rintro ⟨x, d⟩
      cases d with
      | none => exact ⟨x, rfl⟩
      | some r => exact (r.property (h r.val)).elim
    exact NatIso.isIso_of_isIso_app _

theorem main_proof (C : Type u) [SmallCategory C] (Γ : Family.{u, v, w} C) :
    ∃ (T : (C ⥤ Type u) ⥤ (C ⥤ Type u)) (η : 𝟭 (C ⥤ Type u) ⟶ T),
      ∀ F : C ⥤ Type u, IsIso (η.app F) ↔ PreservesFamily Γ F :=
  ⟨detector Γ, point Γ, fixed_iff Γ⟩

end OMA.PointedCoconeTests

theorem OMA.solution : type_of% @OMA.S_mo_295021.main := OMA.PointedCoconeTests.main_proof
