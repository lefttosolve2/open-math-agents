import OMAStatements.S_mo_128548

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.MonoidalCategory

namespace OMA.P_mo_128548

abbrev TG (G : Type) [Group G] := Under (SingleObj.star G)

def obj (G : Type) [Group G] (g : G) : TG G :=
  Under.mk (Y := SingleObj.star G) g

def objects (G : Type) [Group G] : TG G ≃ G where
  toFun x := x.hom
  invFun := obj G
  left_inv x := by
    obtain ⟨Y, f, rfl⟩ := Under.mk_surjective x
    have h : Y = SingleObj.star G := Subsingleton.elim _ _
    subst Y
    rfl
  right_inv _ := rfl

def arr {G : Type} [Group G] (x y : TG G) : x ⟶ y :=
  Under.homMk ((y.hom : G) * (x.hom : G)⁻¹) (by
    change ((y.hom : G) * (x.hom : G)⁻¹) * (x.hom : G) = (y.hom : G)
    simp [mul_assoc])

instance thin {G : Type} [Group G] (x y : TG G) : Subsingleton (x ⟶ y) where
  allEq u v := by
    apply Under.UnderMorphism.ext
    have hu := Under.w u
    have hv := Under.w v
    change (u.right : G) * (x.hom : G) = (y.hom : G) at hu
    change (v.right : G) * (x.hom : G) = (y.hom : G) at hv
    exact mul_right_cancel (hu.trans hv.symm)

def uniq {G : Type} [Group G] (x y : TG G) : Unique (x ⟶ y) where
  default := arr x y
  uniq f := Subsingleton.elim _ _

def arrIso {G : Type} [Group G] (x y : TG G) : x ≅ y where
  hom := arr x y
  inv := arr y x
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

def prodObj {G : Type} [Group G] (x y : TG G) : TG G :=
  obj G ((x.hom : G) * (y.hom : G))

def tensorStruct (G : Type) [Group G] : MonoidalCategoryStruct (TG G) where
  tensorObj := prodObj
  whiskerLeft X {Y Z} _ := arr (prodObj X Y) (prodObj X Z)
  whiskerRight {X Y} _ Z := arr (prodObj X Z) (prodObj Y Z)
  tensorUnit := obj G 1
  associator X Y Z := arrIso (prodObj (prodObj X Y) Z) (prodObj X (prodObj Y Z))
  leftUnitor X := arrIso (prodObj (obj G 1) X) X
  rightUnitor X := arrIso (prodObj X (obj G 1)) X

def monoidal (G : Type) [Group G] : MonoidalCategory (TG G) where
  toMonoidalCategoryStruct := tensorStruct G
  tensorHom_def := by intros; apply Subsingleton.elim
  id_tensorHom_id := by intros; apply Subsingleton.elim
  tensorHom_comp_tensorHom := by intros; apply Subsingleton.elim
  whiskerLeft_id := by intros; apply Subsingleton.elim
  id_whiskerRight := by intros; apply Subsingleton.elim
  associator_naturality := by intros; apply Subsingleton.elim
  leftUnitor_naturality := by intros; apply Subsingleton.elim
  rightUnitor_naturality := by intros; apply Subsingleton.elim
  pentagon := by intros; apply Subsingleton.elim
  triangle := by intros; apply Subsingleton.elim

end OMA.P_mo_128548

open OMA.P_mo_128548

theorem OMA.solution : type_of% @OMA.S_mo_128548.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _
    exact ⟨SingleObj.toEnd M⟩
  · intro C _ _
    exact ⟨⟨MonoidalSingleObj.endMonoidalStarFunctorEquivalence C⟩, inferInstance⟩
  · intro G _
    refine ⟨⟨objects G⟩, fun x y => ⟨uniq x y⟩, ?_, ?_⟩
    · let F : TG G ⥤ Discrete PUnit := (Functor.const _).obj ⟨PUnit.unit⟩
      letI : F.IsEquivalence :=
        { faithful := ⟨fun {X Y} {u v} _ => @Subsingleton.elim (X ⟶ Y) (thin X Y) u v⟩
          full := ⟨fun f => ⟨arr _ _, Subsingleton.elim _ _⟩⟩
          essSurj := ⟨fun y => ⟨obj G 1, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩ }
      exact ⟨F.asEquivalence⟩
    · intro h ⟨e⟩
      letI : Nontrivial G := h
      obtain ⟨a, b, hab⟩ := exists_pair_ne G
      apply hab
      exact Discrete.eq_of_hom
        (e.functor.preimage (arr (e.functor.obj ⟨a⟩) (e.functor.obj ⟨b⟩)))
  · intro G _
    letI := monoidal G
    refine ⟨monoidal G, ?_, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · rfl
    · exact ⟨objects G⟩
    · intro f g
      exact ⟨uniq f g⟩
    · exact ⟨MonoidalSingleObj.endMonoidalStarFunctorEquivalence (TG G)⟩
  · intro G _ x g
    refine ⟨obj G ((g : G) * (x.hom : G)), ⟨Under.homMk g rfl, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨u, hu⟩ := hy
    apply (objects G).injective
    have hw := Under.w u
    change (u.right : G) * (x.hom : G) = (y.hom : G) at hw
    change (u.right : G) = (g : G) at hu
    change (y.hom : G) = (g : G) * (x.hom : G)
    rw [← hu]
    exact hw.symm
