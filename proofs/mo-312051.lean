import OMAStatements.S_mo_312051

namespace OMA.X_mo_312051

open CategoryTheory CategoryTheory.Limits

structure Obj : Type 1 where
  val : Type

instance : Category.{0} Obj where
  Hom X Y := PLift (X = Y) × Bool
  id X := ⟨⟨rfl⟩, false⟩
  comp f g := ⟨⟨f.1.down.trans g.1.down⟩, xor f.2 g.2⟩
  id_comp f := by
    rcases f with ⟨⟨hf⟩, b⟩
    cases b <;> rfl
  comp_id f := by
    rcases f with ⟨⟨hf⟩, b⟩
    cases b <;> rfl
  assoc f g h := by
    rcases f with ⟨⟨hf⟩, bf⟩
    rcases g with ⟨⟨hg⟩, bg⟩
    rcases h with ⟨⟨hh⟩, bh⟩
    cases bf <;> cases bg <;> cases bh <;> rfl

def boolAct (b : Bool) : Bool → Bool :=
  if b then Bool.not else id

lemma boolAct_invol (b : Bool) (x : Bool) : boolAct b (boolAct b x) = x := by
  cases b <;> cases x <;> rfl

lemma boolAct_xor (b₁ b₂ : Bool) (x : Bool) :
    boolAct (xor b₁ b₂) x = boolAct b₂ (boolAct b₁ x) := by
  cases b₁ <;> cases b₂ <;> cases x <;> rfl

def U : Obj ⥤ Type where
  obj _ := Bool
  map f := TypeCat.ofHom (boolAct f.2)
  map_id _ := by
    ext x; rfl
  map_comp f g := by
    ext x
    exact boolAct_xor f.2 g.2 x

lemma U_faithful : U.Faithful where
  map_injective {X Y} f g h := by
    rcases f with ⟨⟨hf⟩, bf⟩
    rcases g with ⟨⟨hg⟩, bg⟩
    have hb : bf = bg := by
      have h0 : boolAct bf false = boolAct bg false := congrArg (fun m => m false) h
      cases bf <;> cases bg <;> simp [boolAct] at h0 ⊢
    subst hb
    rfl

lemma every_hom_isIso {X Y : Obj} (f : X ⟶ Y) : IsIso f := by
  rcases f with ⟨⟨hf⟩, b⟩
  refine ⟨⟨⟨⟨hf.symm⟩, b⟩, ?_, ?_⟩⟩
  · cases b <;> rfl
  · cases b <;> rfl

lemma U_reflectsIsomorphisms : U.ReflectsIsomorphisms where
  reflects f _ := every_hom_isIso f

lemma U_preservesConnectedLimits (J : Type) [SmallCategory J] [IsConnected J] :
    PreservesLimitsOfShape J U where
  preservesLimit {F} :=
    { preserves := fun {c} _ => Nonempty.intro <|
        { lift := fun s => TypeCat.ofHom fun x : s.pt =>
            boolAct (c.π.app (Classical.arbitrary J)).2 (s.π.app (Classical.arbitrary J) x)
          fac := fun s j => by
            let j₀ : J := Classical.arbitrary J
            have hzig : ∀ (k : J),
                ∀ x : s.pt, boolAct (c.π.app k).2 (boolAct (c.π.app j₀).2 (s.π.app j₀ x)) =
                  s.π.app k x := by
              intro k
              have hrel : Zigzag j₀ k := isPreconnected_zigzag j₀ k
              induction hrel with
              | refl =>
                intro x
                exact boolAct_invol (c.π.app j₀).2 (s.π.app j₀ x)
              | tail _ hab ih =>
                intro x
                rcases hab with h | h
                · obtain ⟨f⟩ := h
                  have hc := congrArg (fun u : c.pt ⟶ _ => u.2) (c.w f)
                  have hs := congrArg (fun m => m x) (s.w f)
                  dsimp only [Functor.comp_map] at hs
                  rw [← hc]
                  change boolAct (xor _ _) _ = _
                  rw [boolAct_xor, ih x]
                  exact hs
                · obtain ⟨f⟩ := h
                  rename_i b1 c1 _
                  have hc : xor (c.π.app c1).2 (F.map f).2 = (c.π.app b1).2 :=
                    congrArg (fun u : c.pt ⟶ _ => u.2) (c.w f)
                  have hs : boolAct (F.map f).2 (s.π.app c1 x) = s.π.app b1 x :=
                    congrArg (fun m => m x) (s.w f)
                  have h1 : boolAct (F.map f).2 (boolAct (c.π.app c1).2
                      (boolAct (c.π.app j₀).2 (s.π.app j₀ x))) =
                      boolAct (F.map f).2 (s.π.app c1 x) := by
                    rw [← boolAct_xor, hc, ih x, hs]
                  have h2 := congrArg (boolAct (F.map f).2) h1
                  exact (boolAct_invol (F.map f).2 _).symm.trans (h2.trans (boolAct_invol (F.map f).2 _))
            ext x
            exact hzig j x
          uniq := fun s m hm => by
            let j₀ : J := Classical.arbitrary J
            ext x
            have h0 : boolAct (c.π.app j₀).2 (m x) = s.π.app j₀ x :=
              congrArg (fun k => k x) (hm j₀)
            have h1 := congrArg (boolAct (c.π.app j₀).2) h0
            exact (boolAct_invol (c.π.app j₀).2 (m x)).symm.trans h1 } }

lemma no_small_separating :
    ¬ ∃ S : ObjectProperty Obj, Small.{0} S.FullSubcategory ∧ S.IsSeparating := by
  rintro ⟨S, hSmall, hSep⟩
  have hnotAll : ∃ X : Obj, ¬ S X := by
    by_contra hAll
    push Not at hAll
    have e : Type ≃ S.FullSubcategory :=
      { toFun := fun α => ⟨⟨α⟩, hAll ⟨α⟩⟩
        invFun := fun y => y.obj.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_⟩, _⟩ => rfl }
    have hSmallType : Small.{0} Type := small_of_injective e.injective
    exact not_small_type hSmallType
  obtain ⟨X, hX⟩ := hnotAll
  let f : X ⟶ X := ⟨⟨rfl⟩, false⟩
  let g : X ⟶ X := ⟨⟨rfl⟩, true⟩
  have heq : f = g := by
    refine hSep f g fun G hG u => ?_
    exfalso
    have hGX : G = X := u.1.down
    subst hGX
    exact hX hG
  have hbf : false = true := congrArg Prod.snd heq
  cases hbf

end OMA.X_mo_312051

theorem OMA.solution : type_of% @OMA.S_mo_312051.main :=
  ⟨OMA.X_mo_312051.Obj, inferInstance, OMA.X_mo_312051.U,
    OMA.X_mo_312051.U_faithful,
    OMA.X_mo_312051.U_reflectsIsomorphisms,
    OMA.X_mo_312051.U_preservesConnectedLimits,
    OMA.X_mo_312051.no_small_separating⟩
