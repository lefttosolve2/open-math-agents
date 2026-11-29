import OMAStatements.S_mo_82251

-- Credit: @nijv (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits

namespace OMA.Mo82251

inductive Tri : Type
  | a | b | c
  deriving DecidableEq

structure Indisc.{u} (α : Type) : Type u where
  val : α

instance instGroupoidIndisc.{v, u} (α : Type) : Groupoid.{v} (Indisc.{u} α) where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit

def indiscFunctor.{v, u} {α β : Type} (f : α → β) :
    CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} α) (Indisc.{u} β) where
  obj x := ⟨f x.val⟩
  map _ := PUnit.unit

abbrev i1.{v, u} : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} PUnit) (Indisc.{u} Bool) :=
  indiscFunctor.{v, u} (fun _ => true)
abbrev i2.{v, u} : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} PUnit) (Indisc.{u} Bool) :=
  indiscFunctor.{v, u} (fun _ => false)
abbrev inlF.{v, u} : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) (Indisc.{u} Tri) :=
  indiscFunctor.{v, u} (fun b => if b then .b else .a)
abbrev inrF.{v, u} : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) (Indisc.{u} Tri) :=
  indiscFunctor.{v, u} (fun b => if b then .c else .b)

section Universal

universe v u

variable {C : Type u} [Category.{v} C]

abbrev descObj (F G : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) C) : Indisc.{u} Tri → C
  | ⟨.a⟩ => F.obj ⟨false⟩
  | ⟨.b⟩ => F.obj ⟨true⟩
  | ⟨.c⟩ => G.obj ⟨true⟩

def to1 (F G : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) C) (hFG : F.obj ⟨true⟩ = G.obj ⟨false⟩) :
    (x : Indisc.{u} Tri) → descObj F G x ⟶ F.obj ⟨true⟩
  | ⟨.a⟩ => F.map (PUnit.unit : (⟨false⟩ : Indisc.{u} Bool) ⟶ ⟨true⟩)
  | ⟨.b⟩ => 𝟙 (F.obj ⟨true⟩)
  | ⟨.c⟩ => G.map (PUnit.unit : (⟨true⟩ : Indisc.{u} Bool) ⟶ ⟨false⟩) ≫ eqToHom hFG.symm

def from1 (F G : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) C) (hFG : F.obj ⟨true⟩ = G.obj ⟨false⟩) :
    (x : Indisc.{u} Tri) → F.obj ⟨true⟩ ⟶ descObj F G x
  | ⟨.a⟩ => F.map (PUnit.unit : (⟨true⟩ : Indisc.{u} Bool) ⟶ ⟨false⟩)
  | ⟨.b⟩ => 𝟙 (F.obj ⟨true⟩)
  | ⟨.c⟩ => eqToHom hFG ≫ G.map (PUnit.unit : (⟨false⟩ : Indisc.{u} Bool) ⟶ ⟨true⟩)

lemma to1_comp_from1 (F G : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) C)
    (hFG : F.obj ⟨true⟩ = G.obj ⟨false⟩)
    (x : Indisc.{u} Tri) : to1 F G hFG x ≫ from1 F G hFG x = 𝟙 (descObj F G x) := by
  rcases x with ⟨x⟩
  cases x with
  | a =>
    dsimp [to1, from1, descObj]
    rw [← F.map_comp]
    exact F.map_id ⟨false⟩
  | b =>
    dsimp [to1, from1, descObj]
    exact Category.id_comp _
  | c =>
    dsimp [to1, from1, descObj]
    rw [Category.assoc, ← Category.assoc (eqToHom hFG.symm), eqToHom_trans, eqToHom_refl,
      Category.id_comp, ← G.map_comp]
    exact G.map_id ⟨true⟩

lemma from1_comp_to1 (F G : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) C)
    (hFG : F.obj ⟨true⟩ = G.obj ⟨false⟩)
    (x : Indisc.{u} Tri) : from1 F G hFG x ≫ to1 F G hFG x = 𝟙 (F.obj ⟨true⟩) := by
  rcases x with ⟨x⟩
  cases x with
  | a =>
    dsimp [to1, from1, descObj]
    rw [← F.map_comp]
    exact F.map_id ⟨true⟩
  | b =>
    dsimp [to1, from1, descObj]
    exact Category.id_comp _
  | c =>
    dsimp [to1, from1, descObj]
    rw [Category.assoc, ← Category.assoc (G.map _), ← G.map_comp]
    change eqToHom hFG ≫ G.map (𝟙 (⟨false⟩ : Indisc.{u} Bool)) ≫ eqToHom hFG.symm = _
    rw [G.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

def descFunctor (F G : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) C)
    (hFG : F.obj ⟨true⟩ = G.obj ⟨false⟩) :
    CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Tri) C where
  obj := descObj F G
  map {x y} _ := to1 F G hFG x ≫ from1 F G hFG y
  map_id x := to1_comp_from1 F G hFG x
  map_comp {x y z} _ _ := by
    rw [Category.assoc, ← Category.assoc (from1 F G hFG y), from1_comp_to1, Category.id_comp]

lemma inlF_comp_desc (F G : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) C)
    (hFG : F.obj ⟨true⟩ = G.obj ⟨false⟩) :
    inlF.{v, u} ⋙ descFunctor F G hFG = F := by
  refine CategoryTheory.Functor.ext (fun x => by rcases x with ⟨b⟩; cases b <;> rfl) ?_
  intro x y f
  rcases x with ⟨bx⟩; rcases y with ⟨by_⟩
  cases bx <;> cases by_
  · change to1 F G hFG ⟨.a⟩ ≫ from1 F G hFG ⟨.a⟩ = 𝟙 (F.obj ⟨false⟩) ≫ F.map (𝟙 _) ≫ 𝟙 _
    rw [to1_comp_from1, F.map_id, Category.id_comp, Category.comp_id]
  · change to1 F G hFG ⟨.a⟩ ≫ from1 F G hFG ⟨.b⟩ = 𝟙 _ ≫ F.map _ ≫ 𝟙 _
    dsimp [to1, from1, descObj]; rw [Category.id_comp, Category.comp_id, Category.comp_id]; rfl
  · change to1 F G hFG ⟨.b⟩ ≫ from1 F G hFG ⟨.a⟩ = 𝟙 _ ≫ F.map _ ≫ 𝟙 _
    dsimp [to1, from1, descObj]; rw [Category.id_comp, Category.id_comp, Category.comp_id]; rfl
  · change to1 F G hFG ⟨.b⟩ ≫ from1 F G hFG ⟨.b⟩ = 𝟙 _ ≫ F.map (𝟙 _) ≫ 𝟙 _
    dsimp [to1, from1, descObj]; simp

lemma inrF_comp_desc (F G : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) C)
    (hFG : F.obj ⟨true⟩ = G.obj ⟨false⟩) :
    inrF.{v, u} ⋙ descFunctor F G hFG = G := by
  refine CategoryTheory.Functor.ext (fun x => by rcases x with ⟨b⟩; cases b; exact hFG; rfl) ?_
  intro x y f
  rcases x with ⟨bx⟩; rcases y with ⟨by_⟩
  cases bx <;> cases by_
  · change to1 F G hFG ⟨.b⟩ ≫ from1 F G hFG ⟨.b⟩ =
      eqToHom hFG ≫ G.map (𝟙 (⟨false⟩ : Indisc.{u} Bool)) ≫ eqToHom hFG.symm
    dsimp [to1, from1, descObj]; simp
  · change to1 F G hFG ⟨.b⟩ ≫ from1 F G hFG ⟨.c⟩ = eqToHom hFG ≫ G.map _ ≫ 𝟙 _
    dsimp [to1, from1, descObj]; rw [Category.id_comp, Category.comp_id]; rfl
  · change to1 F G hFG ⟨.c⟩ ≫ from1 F G hFG ⟨.b⟩ = 𝟙 _ ≫ G.map _ ≫ eqToHom hFG.symm
    dsimp [to1, from1, descObj]; rw [Category.id_comp, Category.comp_id]; rfl
  · change to1 F G hFG ⟨.c⟩ ≫ from1 F G hFG ⟨.c⟩ = 𝟙 _ ≫ G.map (𝟙 _) ≫ 𝟙 _
    rw [to1_comp_from1, G.map_id, Category.id_comp, Category.comp_id]

lemma desc_uniq (F G : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Bool) C)
    (hFG : F.obj ⟨true⟩ = G.obj ⟨false⟩)
    (H : CategoryTheory.Functor.{v, v, u, u} (Indisc.{u} Tri) C)
    (hL : inlF.{v, u} ⋙ H = F) (hR : inrF.{v, u} ⋙ H = G) :
    H = descFunctor F G hFG := by
  have h_obj : ∀ x : Indisc.{u} Tri, H.obj x = descObj F G x := by
    rintro ⟨x⟩
    cases x with
    | a => exact congrArg (fun K => K.obj ⟨false⟩) hL
    | b => exact congrArg (fun K => K.obj ⟨true⟩) hL
    | c => exact congrArg (fun K => K.obj ⟨true⟩) hR
  have h_to1 : ∀ x : Indisc.{u} Tri,
      H.map (PUnit.unit : x ⟶ ⟨Tri.b⟩) =
        eqToHom (h_obj x) ≫ to1 F G hFG x ≫ eqToHom (h_obj ⟨Tri.b⟩).symm := by
    rintro ⟨x⟩
    cases x with
    | a =>
      have := Functor.congr_hom hL (X := (⟨false⟩ : Indisc.{u} Bool)) (Y := ⟨true⟩) PUnit.unit
      simpa [to1, descObj, inlF, indiscFunctor] using this
    | b =>
      change H.map (𝟙 (⟨Tri.b⟩ : Indisc.{u} Tri)) =
        eqToHom (h_obj ⟨.b⟩) ≫ 𝟙 (F.obj ⟨true⟩) ≫ eqToHom (h_obj ⟨.b⟩).symm
      simp [H.map_id]
    | c =>
      have := Functor.congr_hom hR (X := (⟨true⟩ : Indisc.{u} Bool)) (Y := ⟨false⟩) PUnit.unit
      simpa [to1, descObj, inrF, indiscFunctor, Category.assoc, eqToHom_trans] using this
  have h_from1 : ∀ y : Indisc.{u} Tri,
      H.map (PUnit.unit : (⟨Tri.b⟩ : Indisc.{u} Tri) ⟶ y) =
        eqToHom (h_obj ⟨Tri.b⟩) ≫ from1 F G hFG y ≫ eqToHom (h_obj y).symm := by
    rintro ⟨y⟩
    cases y with
    | a =>
      have := Functor.congr_hom hL (X := (⟨true⟩ : Indisc.{u} Bool)) (Y := ⟨false⟩) PUnit.unit
      simpa [from1, descObj, inlF, indiscFunctor] using this
    | b =>
      change H.map (𝟙 (⟨Tri.b⟩ : Indisc.{u} Tri)) =
        eqToHom (h_obj ⟨.b⟩) ≫ 𝟙 (F.obj ⟨true⟩) ≫ eqToHom (h_obj ⟨.b⟩).symm
      simp [H.map_id]
    | c =>
      have := Functor.congr_hom hR (X := (⟨false⟩ : Indisc.{u} Bool)) (Y := ⟨true⟩) PUnit.unit
      simpa [from1, descObj, inrF, indiscFunctor, Category.assoc, eqToHom_trans] using this
  refine CategoryTheory.Functor.ext h_obj ?_
  intro x y f
  have hf : f = @CategoryStruct.comp (Indisc.{u} Tri) _ x ⟨Tri.b⟩ y PUnit.unit PUnit.unit := rfl
  rw [hf, H.map_comp, h_to1 x, h_from1 y]
  simp [descFunctor, to1, from1, Category.assoc]

end Universal

abbrev coconeGrpd.{v, u} : PushoutCocone (X := Grpd.of.{v, u} (Indisc.{u} PUnit))
    (Y := Grpd.of.{v, u} (Indisc.{u} Bool)) (Z := Grpd.of.{v, u} (Indisc.{u} Bool))
    i1.{v, u} i2.{v, u} :=
  PushoutCocone.mk (W := Grpd.of.{v, u} (Indisc.{u} Tri)) inlF.{v, u} inrF.{v, u} rfl

def isColimitGrpd.{v, u} : IsColimit coconeGrpd.{v, u} :=
  PushoutCocone.IsColimit.mk (X := Grpd.of.{v, u} (Indisc.{u} PUnit))
    (Y := Grpd.of.{v, u} (Indisc.{u} Bool)) (Z := Grpd.of.{v, u} (Indisc.{u} Bool))
    (W := Grpd.of.{v, u} (Indisc.{u} Tri)) (f := i1.{v, u}) (g := i2.{v, u})
    (inl := inlF.{v, u}) (inr := inrF.{v, u}) rfl
    (fun s => descFunctor s.inl s.inr (congrArg (fun K => K.obj ⟨PUnit.unit⟩) s.condition))
    (fun s => inlF_comp_desc s.inl s.inr _)
    (fun s => inrF_comp_desc s.inl s.inr _)
    (fun s m hL hR => desc_uniq s.inl s.inr _ m hL hR)

abbrev coconeCat.{v, u} : PushoutCocone (X := Cat.of.{v, u} (Indisc.{u} PUnit))
    (Y := Cat.of.{v, u} (Indisc.{u} Bool)) (Z := Cat.of.{v, u} (Indisc.{u} Bool))
    i1.{v, u}.toCatHom i2.{v, u}.toCatHom :=
  PushoutCocone.mk (W := Cat.of.{v, u} (Indisc.{u} Tri))
    inlF.{v, u}.toCatHom inrF.{v, u}.toCatHom rfl

def isColimitCat.{v, u} : IsColimit coconeCat.{v, u} :=
  PushoutCocone.IsColimit.mk (X := Cat.of.{v, u} (Indisc.{u} PUnit))
    (Y := Cat.of.{v, u} (Indisc.{u} Bool)) (Z := Cat.of.{v, u} (Indisc.{u} Bool))
    (W := Cat.of.{v, u} (Indisc.{u} Tri)) (f := i1.{v, u}.toCatHom) (g := i2.{v, u}.toCatHom)
    (inl := inlF.{v, u}.toCatHom) (inr := inrF.{v, u}.toCatHom) rfl
    (fun s => (descFunctor s.inl.toFunctor s.inr.toFunctor
      (congrArg (fun K => K.toFunctor.obj ⟨PUnit.unit⟩) s.condition)).toCatHom)
    (fun s => Cat.Hom.ext (inlF_comp_desc s.inl.toFunctor s.inr.toFunctor _))
    (fun s => Cat.Hom.ext (inrF_comp_desc s.inl.toFunctor s.inr.toFunctor _))
    (fun s m hL hR => Cat.Hom.ext (desc_uniq s.inl.toFunctor s.inr.toFunctor _ m.toFunctor
      (congrArg Cat.Hom.toFunctor hL) (congrArg Cat.Hom.toFunctor hR)))

section Eval

universe w

abbrev eval1 : SSet.{w} ⥤ Type w :=
  (evaluation SimplexCategoryᵒᵖ (Type w)).obj (Opposite.op (SimplexCategory.mk 1))

def constTrueCocone {K : WalkingSpan ⥤ Type w} : Cocone K where
  pt := ULift.{w} Bool
  ι := {
    app := fun _ => ↾fun _ => ULift.up true
    naturality := fun _ _ _ => rfl
  }

end Eval

def testMap.{v, u} : @ComposableArrows (Indisc.{u} Tri) (instGroupoidIndisc.{v, u} Tri).toCategory 1 ⟶
    ULift.{max u v} Bool :=
  ↾fun σ => ULift.up (decide (¬ ((σ.obj ⟨0, by omega⟩).val = .a ∧ (σ.obj ⟨1, by omega⟩).val = .c)))

def edgeAC.{v, u} : @ComposableArrows (Indisc.{u} Tri) (instGroupoidIndisc.{v, u} Tri).toCategory 1 :=
  @ComposableArrows.mk₁ (Indisc.{u} Tri) (instGroupoidIndisc.{v, u} Tri).toCategory
    ⟨Tri.a⟩ ⟨Tri.c⟩ PUnit.unit

lemma not_isColimit_eval1.{v, u} {K : WalkingSpan ⥤ Type (max u v)}
    {c : Cocone K} (hc : IsColimit c)
    (hpt : c.pt = @ComposableArrows (Indisc.{u} Tri) (instGroupoidIndisc.{v, u} Tri).toCategory 1)
    (h_ne : ∀ (j : WalkingSpan) (x : K.obj j),
      ¬ (((eqToHom hpt (c.ι.app j x)).obj ⟨0, by omega⟩).val = .a ∧
         ((eqToHom hpt (c.ι.app j x)).obj ⟨1, by omega⟩).val = .c)) : False := by
  let h1 : c.pt ⟶ ULift.{max u v} Bool := ↾fun _ => ULift.up true
  let h2 : c.pt ⟶ ULift.{max u v} Bool := eqToHom hpt ≫ testMap.{v, u}
  have hw1 : ∀ j, c.ι.app j ≫ h1 = constTrueCocone.{max u v}.ι.app j := fun _ => rfl
  have hw2 : ∀ j, c.ι.app j ≫ h2 = constTrueCocone.{max u v}.ι.app j := by
    intro j
    ext x
    dsimp [h2, testMap, constTrueCocone]
    exact decide_eq_true (h_ne j x)
  have heq : h1 = h2 :=
    (hc.uniq constTrueCocone.{max u v} h1 hw1).trans
      (hc.uniq constTrueCocone.{max u v} h2 hw2).symm
  have hval := congrArg (fun (f : c.pt ⟶ ULift.{max u v} Bool) => f (eqToHom hpt.symm edgeAC.{v, u})) heq
  have hcancel : eqToHom hpt (eqToHom hpt.symm edgeAC.{v, u}) = edgeAC.{v, u} := by
    change (eqToHom hpt.symm ≫ eqToHom hpt) edgeAC.{v, u} = edgeAC.{v, u}
    simp
  have hval' : ULift.up true = testMap.{v, u} edgeAC.{v, u} := by
    simpa [h1, h2, hcancel] using hval
  have hfalse : testMap.{v, u} edgeAC.{v, u} = ULift.up false := by
    rfl
  rw [hfalse] at hval'
  cases hval'

lemma not_leftAdjoint_grpd.{v, u} : ¬ (Grpd.forgetToCat.{v, u} ⋙ nerveFunctor.{v, u}).IsLeftAdjoint := by
  intro h
  have : PreservesColimitsOfSize.{0, 0} (Grpd.forgetToCat.{v, u} ⋙ nerveFunctor.{v, u}) :=
    (Adjunction.ofIsLeftAdjoint (Grpd.forgetToCat.{v, u} ⋙ nerveFunctor.{v, u})).leftAdjoint_preservesColimits
  have hcN : IsColimit ((Grpd.forgetToCat.{v, u} ⋙ nerveFunctor.{v, u}).mapCocone coconeGrpd.{v, u}) :=
    isColimitOfPreserves (Grpd.forgetToCat.{v, u} ⋙ nerveFunctor.{v, u}) isColimitGrpd.{v, u}
  have hc1 : IsColimit (eval1.{max u v}.mapCocone
      ((Grpd.forgetToCat.{v, u} ⋙ nerveFunctor.{v, u}).mapCocone coconeGrpd.{v, u})) :=
    isColimitOfPreserves eval1.{max u v} hcN
  refine not_isColimit_eval1.{v, u} hc1 rfl (fun j x => ?_)
  cases j with
  | none =>
    rintro ⟨h0, _⟩
    exact Tri.noConfusion h0
  | some p =>
    cases p with
    | left =>
      rintro ⟨_, h1⟩
      let hx : @ComposableArrows (Indisc.{u} Bool) (instGroupoidIndisc.{v, u} Bool).toCategory 1 := x
      change (if (hx.obj ⟨1, by omega⟩).val then Tri.b else Tri.a) = Tri.c at h1
      split at h1 <;> cases h1
    | right =>
      rintro ⟨h0, _⟩
      let hx : @ComposableArrows (Indisc.{u} Bool) (instGroupoidIndisc.{v, u} Bool).toCategory 1 := x
      change (if (hx.obj ⟨0, by omega⟩).val then Tri.c else Tri.b) = Tri.a at h0
      split at h0 <;> cases h0

lemma not_leftAdjoint_cat.{v, u} : ¬ (nerveFunctor.{v, u}).IsLeftAdjoint := by
  intro h
  have : PreservesColimitsOfSize.{0, 0} nerveFunctor.{v, u} :=
    (Adjunction.ofIsLeftAdjoint nerveFunctor.{v, u}).leftAdjoint_preservesColimits
  have hcN : IsColimit (nerveFunctor.{v, u}.mapCocone coconeCat.{v, u}) :=
    isColimitOfPreserves nerveFunctor.{v, u} isColimitCat.{v, u}
  have hc1 : IsColimit (eval1.{max u v}.mapCocone (nerveFunctor.{v, u}.mapCocone coconeCat.{v, u})) :=
    isColimitOfPreserves eval1.{max u v} hcN
  refine not_isColimit_eval1.{v, u} hc1 rfl (fun j x => ?_)
  cases j with
  | none =>
    rintro ⟨h0, _⟩
    exact Tri.noConfusion h0
  | some p =>
    cases p with
    | left =>
      rintro ⟨_, h1⟩
      let hx : @ComposableArrows (Indisc.{u} Bool) (instGroupoidIndisc.{v, u} Bool).toCategory 1 := x
      change (if (hx.obj ⟨1, by omega⟩).val then Tri.b else Tri.a) = Tri.c at h1
      split at h1 <;> cases h1
    | right =>
      rintro ⟨h0, _⟩
      let hx : @ComposableArrows (Indisc.{u} Bool) (instGroupoidIndisc.{v, u} Bool).toCategory 1 := x
      change (if (hx.obj ⟨0, by omega⟩).val then Tri.c else Tri.b) = Tri.a at h0
      split at h0 <;> cases h0

end OMA.Mo82251

theorem OMA.solution : type_of% @OMA.S_mo_82251.main :=
  ⟨OMA.Mo82251.not_leftAdjoint_grpd, OMA.Mo82251.not_leftAdjoint_cat⟩
